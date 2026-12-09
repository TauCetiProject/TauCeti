/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.Orientation
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Metric
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.SymplecticOrientation
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.TimeForm

/-!
# The circle and time forms of a symplectic suspension in the kernel of `δ_ω`

Let `φ` be a symplectomorphism of a symplectic surface `(M, σ)`, let
`Y_φ = (ℝ × M) / ((t, x) ∼ (t + 1, φ⁻¹ x))` be its smooth mapping torus and let
`X_φ = (ℝ / ℤ)_s × Y_φ` carry the symplectic form `Ω = ds ∧ dt + σ_v`
(`TauCeti.SmoothMappingTorus.suspensionForm`) and a block almost complex structure `J`
(`TauCeti.SmoothMappingTorus.suspensionAlmostComplexStructure`). Give `X_φ` the metric
`g(u, w) = Ω(u, J w)` of the compatible pair `(Ω, J)`
(`TauCeti.SmoothTwoForm.Compatible.metric`).

The circle form `ds` and the time form `dt` are closed, and `J₁ ds = dt`, `J₁ dt = -ds` for the
dual structure `J₁ a = -a ∘ J` on one-forms. Since the Kähler form of `J` for the metric `g` is
`Ω`, which is closed, the Kähler identity `d*a = -⟨ω, d(J₁ a)⟩` makes both forms coclosed, so they
lie in the kernel of Taubes's complex-linear deformation operator `δ_ω`
(`TauCeti.SeibergWitten.complexDeformationOperator`). With the orientation of `X_φ` given by the
circle followed by the orientation of `Y_φ` (`dt`, then the symplectic orientation of `σ`), which
is the symplectic orientation of `Ω`, the structure `J` is compatible with the metric and the
orientation, as `δ_ω` requires.

Taubes's canonical homology orientation is the complex orientation of `det δ_ω`, and it is read
off through complex frames of `ker δ_ω` and of a complement of its range
(`TauCeti.SeibergWitten.`
`isComplexPositiveDetLine_complexDeformationOperator_detLineEquivOfIsCompl_symm_tmul`). When
`ker δ_ω` is two-dimensional, as when `b₁(Y_φ) = 1`, the frame `(ds, dt)` of `ker δ_ω`, with `ds`
first, is complex positive. This is the `H¹` half of the comparison of the canonical homology
orientation of `S¹ × Y_φ` with its product orientation; the `H⁰ ⊕ H⁺` half is the frame
`(1, ω_u)` (`TauCeti.SeibergWitten.deformationTargetComplexStructure_mk_zero_eq`).

## Main results

* `TauCeti.SeibergWitten.complexDeformationOperator_eq_zero_of_inner_eq_eval₂`: for a metric
  `g(u, w) = σ(u, J w)` with `σ` closed, a closed one-form `a` with `J₁ a` closed lies in the
  kernel of `δ_ω`.
* `TauCeti.SmoothMappingTorus.isCompatibleOrientation_suspensionAlmostComplexStructure`: for the
  metric of `(Ω, J)`, the block structure `J` is compatible with the product orientation of
  `X_φ`.
* `TauCeti.SmoothMappingTorus.`
  `complexDeformationOperator_suspensionAlmostComplexStructure_mpullback_fst_timeForm` and
  `TauCeti.SmoothMappingTorus.`
  `complexDeformationOperator_suspensionAlmostComplexStructure_mpullback_snd_timeForm`:
  `δ_ω ds = 0` and `δ_ω dt = 0`.
* `TauCeti.SmoothMappingTorus.`
  `isComplexPositiveDetLine_complexDeformationOperator_detLineEquivOfIsCompl_symm_tmul_timeForm`:
  when `ker δ_ω` has dimension two, the frame `(ds, dt)` of `ker δ_ω` is complex positive.

## References

* C. H. Taubes, *GR = SW: Counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609: the complex-linear deformation operator and the canonical homology orientation.
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127–158: the symplectic suspension `S¹ × Y_φ` and its block almost complex structures.
* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005, §3.1 (the
  Kähler identities).
-/

public section

open Bundle LinearMap Module exteriorPower
open scoped Manifold ContDiff RealInnerProductSpace

namespace TauCeti

namespace SeibergWitten

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Closed one-forms with closed `J`-rotation lie in `ker δ_ω` for the metric of a closed
compatible form.** Let the metric of an oriented four-manifold be `g(u, w) = σ(u, J w)` for a
closed two-form `σ`, with `J` compatible with the metric and the orientation. Then the Kähler form
of `J` is `σ`, and a closed one-form `a` whose rotation `J₁ a` is closed satisfies `δ_ω a = 0`. -/
theorem complexDeformationOperator_eq_zero_of_inner_eq_eval₂
    {o : Manifold.Orientation I M (Fin (2 + 2))} {J : SmoothAlmostComplexStructure I M}
    (hJo : J.IsCompatibleOrientation o) {σ : SmoothTwoForm I M} (hσ : σ.IsClosed)
    (hg : ∀ x u w, ⟪u, w⟫ = σ.eval₂ x u (J x w)) {a : SmoothForm I M ℝ 1}
    (ha : mextDerivₗ I 1 a = 0) (hJa : mextDerivₗ I 1 (J.covectorComplexStructure a) = 0) :
    complexDeformationOperator o J hJo a = 0 := by
  refine
    complexDeformationOperator_eq_zero_of_mextDeriv_eq_zero_of_mextDeriv_covectorComplexStructure
      hJo ?_ ha hJa
  rw [SmoothAlmostComplexStructure.kahlerTwoForm_eq_of_inner_eq hg]
  exact (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero σ).1 hσ

end SeibergWitten

namespace SmoothMappingTorus

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] {φ : M ≃ₘ⟮I, I⟯ M}
  {σ : SmoothTwoForm I M} {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}
  {K : ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace I p.2)}
  {hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun p ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
      p.2 (K p).toLinearMap.toContinuousLinearMap)}
  {hs : ∀ p : (ℝ × ℝ) × M, K (p.1 + (1, 0), p.2) = K p}
  {ht : ∀ (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
    mfderiv I I φ.symm p.2 (K p v) = K (p.1 + (0, 1), φ.symm p.2) (mfderiv I I φ.symm p.2 v)}
  [RiemannianBundle
    (fun q : UnitAddCircle × SmoothMappingTorus φ ↦ TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q)]

/-- **The block structure is compatible with the product orientation.** Let `σ` be nondegenerate
on a surface and let the metric of `X_φ = (ℝ / ℤ) × Y_φ` be `g(u, w) = Ω(u, J w)` for the block
structure `J`. Then `J` is compatible with the metric and with the orientation of `X_φ` given by
the circle followed by the orientation of `Y_φ` (`dt`, then the symplectic orientation of `σ`),
which is the symplectic orientation of `Ω = ds ∧ dt + σ_v`. -/
theorem isCompatibleOrientation_suspensionAlmostComplexStructure (hσn : σ.IsNondegenerate)
    (hE : finrank ℝ E = 2)
    (hg : ∀ q u w, ⟪u, w⟫ =
      (suspensionForm φ σ hσ).eval₂ q u (suspensionAlmostComplexStructure φ hK hs ht q w)) :
    (suspensionAlmostComplexStructure φ hK hs ht).IsCompatibleOrientation
      ((AddCircle.orientation 1).prod (orientation φ (hσn.orientation hE)
        (hσn.isOrientationPreservingAt_orientation hE hσn hE φ.contMDiff hσ))) := by
  refine SmoothAlmostComplexStructure.isCompatibleOrientation_of_symplectic _
    ((isNondegenerate_suspensionForm_iff (hσ := hσ)).2 hσn) hg fun q ↦ ?_
  rw [← orientation_suspensionForm hσn hE,
    SmoothTwoForm.IsNondegenerate.orientationAt_orientation]

variable [IsContMDiffRiemannianBundle (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ (ℝ × (ℝ × E))
    (fun q : UnitAddCircle × SmoothMappingTorus φ ↦ TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q)]
  {o : Manifold.Orientation (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (UnitAddCircle × SmoothMappingTorus φ)
    (Fin (2 + 2))}

/-- **The circle form lies in the kernel of `δ_ω`.** For the metric `g(u, w) = Ω(u, J w)` of a
block structure `J` on `(ℝ / ℤ) × Y_φ`, the circle form `ds` satisfies `δ_ω ds = 0`. -/
theorem complexDeformationOperator_suspensionAlmostComplexStructure_mpullback_fst_timeForm
    (hg : ∀ q u w, ⟪u, w⟫ =
      (suspensionForm φ σ hσ).eval₂ q u (suspensionAlmostComplexStructure φ hK hs ht q w))
    (hJo : (suspensionAlmostComplexStructure φ hK hs ht).IsCompatibleOrientation o) :
    SeibergWitten.complexDeformationOperator o _ hJo
      (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1)) = 0 := by
  -- `X_φ` is four-dimensional, so `M` is a surface and the two-form `σ` is closed.
  have hE : finrank ℝ E ≤ 2 := by
    have h := o.card_eq
    simp only [Fintype.card_fin, finrank_prod, finrank_self] at h
    omega
  refine SeibergWitten.complexDeformationOperator_eq_zero_of_inner_eq_eval₂ hJo
    (isClosed_suspensionForm_iff.2 (SmoothForm.isClosed_of_finrank_le hE σ)) hg
    ((SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).1
      ((AddCircle.isClosed_timeForm 1).mpullback _ _)) ?_
  rw [covectorComplexStructure_suspensionAlmostComplexStructure_mpullback_fst_timeForm]
  exact (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).1 ((isClosed_timeForm φ).mpullback _ _)

/-- **The time form lies in the kernel of `δ_ω`.** For the metric `g(u, w) = Ω(u, J w)` of a
block structure `J` on `(ℝ / ℤ) × Y_φ`, the time form `dt` satisfies `δ_ω dt = 0`. -/
theorem complexDeformationOperator_suspensionAlmostComplexStructure_mpullback_snd_timeForm
    (hg : ∀ q u w, ⟪u, w⟫ =
      (suspensionForm φ σ hσ).eval₂ q u (suspensionAlmostComplexStructure φ hK hs ht q w))
    (hJo : (suspensionAlmostComplexStructure φ hK hs ht).IsCompatibleOrientation o) :
    SeibergWitten.complexDeformationOperator o _ hJo
      (SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ)) = 0 := by
  rw [← covectorComplexStructure_suspensionAlmostComplexStructure_mpullback_fst_timeForm φ hK hs ht]
  exact (SeibergWitten.isComplexLinearMap_complexDeformationOperator o _ hJo
    ).apply_apply_eq_zero_of_apply_eq_zero
      (complexDeformationOperator_suspensionAlmostComplexStructure_mpullback_fst_timeForm hg hJo)

open SeibergWitten in
/-- **The frame `(ds, dt)` of `ker δ_ω` is complex positive.** Let the metric of
`X_φ = (ℝ / ℤ) × Y_φ` be `g(u, w) = Ω(u, J w)` for a block structure `J`, and suppose that
`ker δ_ω` has dimension two. Let `C` be a `J′`-stable complement of the range of `δ_ω` containing
`(f, 0)`, framed by `(f, 0), (0, η), u₀, J′ u₀, …` with `η = (√2 / 2) f Ω`, and let `ψ` be positive
on that frame. Then the circle and time forms `(ds, dt)`,
with `ds` first, together with `ψ` give a complex-positive orientation of the determinant line of
`δ_ω`. -/
theorem isComplexPositiveDetLine_complexDeformationOperator_detLineEquivOfIsCompl_symm_tmul_timeForm
    (hg : ∀ q u w, ⟪u, w⟫ =
      (suspensionForm φ σ hσ).eval₂ q u (suspensionAlmostComplexStructure φ hK hs ht q w))
    (hJo : (suspensionAlmostComplexStructure φ hK hs ht).IsCompatibleOrientation o)
    [FiniteDimensional ℝ (ker (SeibergWitten.complexDeformationOperator o _ hJo))]
    {C : Submodule ℝ (SmoothForm (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (UnitAddCircle × SmoothMappingTorus φ)
      ℝ 0 × SmoothForm.selfDualForms (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) o)}
    (hC : IsCompl (range (SeibergWitten.complexDeformationOperator o _ hJo)) C)
    (hCJ : ∀ y ∈ C, SeibergWitten.deformationTargetComplexStructure o _ hJo y ∈ C) {c : ℕ}
    (hker : finrank ℝ (ker (SeibergWitten.complexDeformationOperator o _ hJo)) = 2)
    (hCc : finrank ℝ C = 2 * c + 2)
    {f : SmoothForm (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (UnitAddCircle × SmoothMappingTorus φ) ℝ 0}
    (hfC : (f, 0) ∈ C) {η : SmoothForm.selfDualForms (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) o}
    (hη : (η : SmoothForm _ _ ℝ 2) =
      (√2 / 2 : ℝ) • SmoothForm.wedge (suspensionForm φ σ hσ) f)
    {u : Fin c → C} {ψ : Dual ℝ (detLine ℝ C)}
    (hψ : 0 < ψ (ιMulti ℝ _ ((Fin.cons ⟨(f, 0), hfC⟩ (Fin.cons
      ⟨(0, η), SeibergWitten.zero_mk_mem_of_mk_zero_mem o _ hJo hCJ hfC
        (by rwa [SmoothAlmostComplexStructure.kahlerTwoForm_eq_of_inner_eq hg])⟩
        (((deformationTargetComplexStructure o _ hJo).restrict C hCJ).complexRealFrame u)) :
          Fin (2 * c + 1 + 1) → C) ∘ Fin.cast hCc))) :
    (SeibergWitten.isComplexLinearMap_complexDeformationOperator o _ hJo).IsComplexPositiveDetLine
      ((LinearMap.detLineEquivOfIsCompl hC).symm
        (ιMulti ℝ _ (![⟨SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1),
            mem_ker.2
              (complexDeformationOperator_suspensionAlmostComplexStructure_mpullback_fst_timeForm
                hg hJo)⟩,
          ⟨SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ),
            mem_ker.2
              (complexDeformationOperator_suspensionAlmostComplexStructure_mpullback_snd_timeForm
                hg hJo)⟩] ∘ Fin.cast hker) ⊗ₜ ψ)) := by
  -- `M` is nonempty, since otherwise all forms on `X_φ` vanish and `ker δ_ω` is zero.
  have : Nonempty M := by
    by_contra hM
    rw [not_nonempty_iff] at hM
    have : Subsingleton (SmoothForm (𝓘(ℝ).prod (𝓘(ℝ).prod I))
        (UnitAddCircle × SmoothMappingTorus φ) ℝ 1) :=
      ⟨fun a b ↦ Subtype.ext (funext fun q ↦
        (hM.false (uncurry_mk_surjective φ q.2).choose.2).elim)⟩
    rw [finrank_zero_of_subsingleton] at hker
    exact absurd hker (by norm_num)
  set ds : SmoothForm (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (UnitAddCircle × SmoothMappingTorus φ) ℝ 1 :=
    SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1)
  have hds := mem_ker.2
    (complexDeformationOperator_suspensionAlmostComplexStructure_mpullback_fst_timeForm hg hJo)
  -- The complex frame of `ds` in `ker δ_ω` is `(ds, dt)`.
  have hframe : ((suspensionAlmostComplexStructure φ hK hs ht).covectorComplexStructure.restrict
      _ fun _ hx ↦ (SeibergWitten.isComplexLinearMap_complexDeformationOperator o _ hJo
        ).apply_apply_eq_zero_of_apply_eq_zero hx).complexRealFrame ![⟨ds, hds⟩] =
      ![⟨ds, hds⟩, ⟨SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ), mem_ker.2
        (complexDeformationOperator_suspensionAlmostComplexStructure_mpullback_snd_timeForm
          hg hJo)⟩] := by
    funext k
    refine Subtype.ext ?_
    refine (AlmostComplexStructure.coe_complexRealFrame_restrict _ _ _ _ k).trans ?_
    have h : (fun i ↦ ((![⟨ds, hds⟩] : Fin 1 → ker _) i : SmoothForm _ _ ℝ 1)) = ![ds] := by
      funext i
      fin_cases i
      rfl
    rw [h, complexRealFrame_covectorComplexStructure_suspensionAlmostComplexStructure]
    fin_cases k <;> rfl
  have hind : LinearIndependent ℝ
      (((suspensionAlmostComplexStructure φ hK hs ht).covectorComplexStructure.restrict
        _ fun _ hx ↦ (SeibergWitten.isComplexLinearMap_complexDeformationOperator o _ hJo
          ).apply_apply_eq_zero_of_apply_eq_zero hx).complexRealFrame ![⟨ds, hds⟩]) := by
    rw [hframe]
    refine LinearIndependent.of_comp (ker _).subtype ?_
    convert linearIndependent_mpullback_fst_timeForm_mpullback_snd_timeForm φ using 1
    funext k
    fin_cases k <;> rfl
  have h := isComplexPositiveDetLine_complexDeformationOperator_detLineEquivOfIsCompl_symm_tmul
      o _ hJo hC hCJ (n := 1) hker hCc hind hfC
      (by rwa [SmoothAlmostComplexStructure.kahlerTwoForm_eq_of_inner_eq hg]) hψ
  rw [hframe] at h
  exact h

end SmoothMappingTorus

end TauCeti
