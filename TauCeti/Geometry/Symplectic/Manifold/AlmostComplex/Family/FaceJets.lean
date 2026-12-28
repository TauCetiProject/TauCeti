/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.FaceJets
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family.Extension
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.IteratedDeriv.CompCongr
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Endomorphism.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Endomorphism.FaceJets
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.Retraction
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Polar

/-!
# Families of compatible almost complex structures with prescribed corner jets

Let `σ` be a nondegenerate two-form on a σ-compact manifold `M`, let `N` be a further σ-compact
manifold, such as the domain of a family of curves, and let `ι` be a finite type. This file
constructs smooth families `J` of `σ`-compatible almost complex structures on `M`, parametrized by
`(ι → ℝ) × N`, whose derivatives of all orders in the direction normal to each of finitely many
coordinate faces `t i = c` are prescribed. The faces may meet in corners of any codimension.

The derivatives are taken at a fixed point of `N × M`, so on a fixed tangent space, and are again
endomorphisms of this space. The prescribed derivatives `a φ m` at a face `φ` must come from
`σ`-compatible structures: we require that at each face separately they are the normal derivatives
of some smooth family of `σ`-compatible structures. If moreover the derivatives agree to all orders
where two faces meet, there is one family for all the faces. Both conditions are necessary.

The faces are whole hyperplanes, and not only the parts of them which bound an orthant or a cube.

## Main definitions

* `TauCeti.ContMDiffAlmostComplexStructureFamily.endomorphismField`: a family parametrized by
  `(ι → ℝ) × N`, as a function on `(ι → ℝ) × (N × M)` with values in the endomorphisms of the model
  space. Its normal derivatives are described by `TauCeti.HasFaceJets`.

## Main results

* `TauCeti.ContMDiffAlmostComplexStructureFamily.exists_compatible_hasFaceJets`: compatible families
  with prescribed normal derivatives.
* `TauCeti.ContMDiffAlmostComplexStructureFamily.exists_compatible_hasFaceJets_iff`: the conditions
  on the prescribed derivatives are necessary and sufficient.
* `TauCeti.ContMDiffAlmostComplexStructureFamily.exists_compatible_hasFaceJets_eqOn`: the relative
  version, in which the family is also prescribed over a closed subset of `N × M`.

## Implementation notes

The compatible structures do not form a linear space. We first solve the corresponding linear
problem for tangent endomorphisms
(`TauCeti.FaceJetsCompatible.exists_contMDiff_tangentEndomorphism_hasFaceJets_eqOn`). At the faces
its solution is a compatible structure, so near the faces it can be retracted onto the compatible
structures by `TauCeti.SmoothTwoForm.compatibleRetraction`. The derivatives of a composition depend
only on those of the inner function, and the retraction fixes compatible structures, so this does
not change the normal derivatives. Away from the faces the family is continued by cutoff
interpolation (`TauCeti.ContMDiffAlmostComplexStructureFamily.exists_compatible_eqOn`).

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Sections 2.5 and 4.1.
* P. Seidel, *Fukaya categories and Picard–Lefschetz theory*, Section 9 (consistent choices of
  perturbation data over spaces with corners).
-/

public section

open Bundle Function Set Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace ContMDiffAlmostComplexStructureFamily

section Field

variable {ι EN HN N : Type*} [Fintype ι] [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]
  {n : ℕ∞}

/-- A family of almost complex structures parametrized by `(ι → ℝ) × N`, as a function of the
parameters `t : ι → ℝ` and the point `(z, x)` of `N × M`, with values in the endomorphisms of the
model space `E`, which is the tangent space `T_x M` by definition. Its derivatives in `t` at a fixed
`(z, x)` are derivatives in the fixed vector space `End(T_x M)`. It is `C^n` in all variables only
as a section of `End(TM)`; see `contMDiff_endomorphismField`. -/
def endomorphismField
    (J : ContMDiffAlmostComplexStructureFamily I M (𝓘(ℝ, ι → ℝ).prod IN) ((ι → ℝ) × N) n)
    (p : (ι → ℝ) × (N × M)) : E →L[ℝ] E :=
  J.toEndomorphism ((p.1, p.2.1), p.2.2)

/-- The values of the field are those of the family. -/
theorem endomorphismField_apply
    (J : ContMDiffAlmostComplexStructureFamily I M (𝓘(ℝ, ι → ℝ).prod IN) ((ι → ℝ) × N) n)
    (p : (ι → ℝ) × (N × M)) :
    J.endomorphismField p = J.toEndomorphism ((p.1, p.2.1), p.2.2) :=
  (rfl)

/-- The field of a `C^n` family is jointly `C^n` as a section of `End(TM)` along the projection to
`M`. -/
theorem contMDiff_endomorphismField
    (J : ContMDiffAlmostComplexStructureFamily I M (𝓘(ℝ, ι → ℝ).prod IN) ((ι → ℝ) × N) n) :
    ContMDiff (𝓘(ℝ, ι → ℝ).prod (IN.prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n fun p ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2.2 (J.endomorphismField p) :=
  J.contMDiff.comp ((contMDiff_fst.prodMk contMDiff_snd.fst).prodMk contMDiff_snd.snd)

/-- At a fixed point of `N × M`, the field of a `C^n` family is a `C^n` function of the parameters
`t : ι → ℝ`. -/
theorem contDiff_endomorphismField
    (J : ContMDiffAlmostComplexStructureFamily I M (𝓘(ℝ, ι → ℝ).prod IN) ((ι → ℝ) × N) n)
    (y : N × M) : ContDiff ℝ n fun t ↦ J.endomorphismField (t, y) :=
  contMDiff_iff_contDiff.1 fun t ↦ (Manifold.contMDiffAt_endomorphism_const_iff (I := I)
    (x := y.2)).1 (J.contMDiff_endomorphismField.comp (contMDiff_id.prodMk contMDiff_const) t)

end Field

variable [FiniteDimensional ℝ E] {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)

section Correction

variable [T2Space M] [SigmaCompactSpace M] {J₀ : SmoothAlmostComplexStructure I M}
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  [IsManifold IP ∞ P] [T2Space P] [SigmaCompactSpace P]

omit [FiniteDimensional ℝ EP] [IsManifold IP ∞ P] [T2Space P] [SigmaCompactSpace P] [T2Space M]
  [SigmaCompactSpace M] in
/-- The pointwise structure of a family, read as a continuous endomorphism. -/
private theorem toContinuousLinearMap_almostComplexStructureAt
    (J : ContMDiffAlmostComplexStructureFamily I M IP P ⊤) (q : P × M) :
    (LinearMap.toContinuousLinearMap (J.almostComplexStructureAt q).toLinearMap :
      TangentSpace I q.2 →L[ℝ] TangentSpace I q.2) = J.toEndomorphism q :=
  ContinuousLinearMap.ext fun v ↦
    LinearMap.congr_fun (J.almostComplexStructureAt_toLinearMap q) v

/-- **Retracting near a closed set.** Let `f` be a smooth family of tangent endomorphisms which at
each point of a closed set `F` is a compatible structure. Then some smooth family of compatible
structures is the retraction of `f` near `F`, and is equal to a given compatible family `G` at all
points where `f` is. -/
private theorem exists_compatible_eventually_eq_compatibleRetraction (h₀ : σ.Compatible J₀)
    {G : ContMDiffAlmostComplexStructureFamily I M IP P ⊤}
    (hG : ∀ q : P × M, (hσ.symplecticFormAt q.2).Compatible (G.almostComplexStructureAt q))
    {f : P × M → E →L[ℝ] E}
    (hf : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ fun q : P × M ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        q.2 (f q))
    {F : Set (P × M)} (hF : IsClosed F)
    (hfF : ∀ q ∈ F, ∃ K : ContMDiffAlmostComplexStructureFamily I M IP P ⊤,
      (hσ.symplecticFormAt q.2).Compatible (K.almostComplexStructureAt q) ∧
        f q = K.toEndomorphism q) :
    ∃ J : ContMDiffAlmostComplexStructureFamily I M IP P ⊤,
      (∀ q : P × M, (hσ.symplecticFormAt q.2).Compatible (J.almostComplexStructureAt q)) ∧
      (∀ᶠ q in 𝓝ˢ F, J.toEndomorphism q = σ.compatibleRetraction J₀ q.2 (f q)) ∧
      ∀ q, f q = G.toEndomorphism q → J.toEndomorphism q = G.toEndomorphism q := by
  classical
  have := I.locallyCompactSpace
  have := IP.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace HP P
  obtain ⟨W, hW, hKW, hWK, hs⟩ := h₀.exists_isOpen_contMDiffOn_compatibleRetraction
    (IP := IP.prod I) (f := (Prod.snd : P × M → M)) (A := f) contMDiff_snd hf
  have (q : P × M) : Nonempty (AlmostComplexStructure (TangentSpace I q.2)) :=
    ⟨J₀.almostComplexStructureAt q.2⟩
  choose! K hKc hKf using hWK
  obtain ⟨V, hV, hFV, hVW⟩ := normal_exists_closure_subset hF hW fun q hq ↦ by
    obtain ⟨K, hK, hfK⟩ := hfF q hq
    exact hKW q (K.almostComplexStructureAt q) hK
      (hfK.trans (toContinuousLinearMap_almostComplexStructureAt K q).symm)
  obtain ⟨J, hJ, hJK, -, hJG⟩ := exists_compatible_eqOn hσ hG K hKc hW isClosed_closure hVW
    (hs.congr fun q hq ↦ congrArg _ (hKf q hq))
  refine ⟨J, hJ, ?_, fun q hq ↦ ?_⟩
  · filter_upwards [hV.mem_nhdsSet.2 hFV] with q hq
    rw [← toContinuousLinearMap_almostComplexStructureAt J q, hJK q (subset_closure hq)]
    exact hKf q (hVW (subset_closure hq))
  · -- The retraction fixes the compatible structure `G`.
    rw [← toContinuousLinearMap_almostComplexStructureAt J q, hJG q fun hqW ↦ ?_]
    · exact toContinuousLinearMap_almostComplexStructureAt G q
    refine AlmostComplexStructure.toLinearMap_injective (LinearMap.toContinuousLinearMap.injective
      ((hKf q hqW).trans ?_))
    rw [hq, ← toContinuousLinearMap_almostComplexStructureAt G q]
    exact h₀.compatibleRetraction_toContinuousLinearMap (hG q)

end Correction

section FaceJets

variable {ι EN HN N : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup EN]
  [NormedSpace ℝ EN] [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N]
  [ChartedSpace HN N] {Φ : Set (ι × ℝ)} {a : ι × ℝ → ℕ → (ι → ℝ) × (N × M) → E →L[ℝ] E}

/-- **The jets of the retraction.** If a curve `u` of tangent endomorphisms at a point of `M` has
the jets of the family `K` of compatible structures along the coordinate `i` of the parameters,
then so does its retraction onto the compatible structures. -/
private theorem iteratedDeriv_compatibleRetraction_comp {J₀ : SmoothAlmostComplexStructure I M}
    (h₀ : σ.Compatible J₀)
    {K : ContMDiffAlmostComplexStructureFamily I M (𝓘(ℝ, ι → ℝ).prod IN) ((ι → ℝ) × N) ⊤}
    (hK : ∀ q : ((ι → ℝ) × N) × M,
      (hσ.symplecticFormAt q.2).Compatible (K.almostComplexStructureAt q))
    {u : ℝ → E →L[ℝ] E} (hu : ContDiff ℝ ∞ u) (i : ι) (c : ℝ) (t : ι → ℝ) (y : N × M)
    (hj : ∀ m, iteratedDeriv m u c =
      iteratedDeriv m (fun s ↦ K.endomorphismField (update t i s, y)) c) (m : ℕ) :
    iteratedDeriv (F := E →L[ℝ] E) m (fun s ↦ σ.compatibleRetraction J₀ y.2 (u s)) c =
      iteratedDeriv m (fun s ↦ K.endomorphismField (update t i s, y)) c := by
  have hm : (m : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hKs : ContDiff ℝ ∞ fun s ↦ K.endomorphismField (update t i s, y) :=
    (K.contDiff_endomorphismField y).comp (contDiff_update ∞ t i)
  have hKfix (s : ℝ) : σ.compatibleRetraction J₀ y.2 (K.endomorphismField (update t i s, y)) =
      K.endomorphismField (update t i s, y) := by
    rw [endomorphismField_apply, ← toContinuousLinearMap_almostComplexStructureAt]
    exact h₀.compatibleRetraction_toContinuousLinearMap (hK ((update t i s, y.1), y.2))
  have hR := h₀.contDiffAt_compatibleRetraction (hK ((update t i c, y.1), y.2)) (A₀ := u c) (by
    rw [toContinuousLinearMap_almostComplexStructureAt]
    have h0 : u c = K.endomorphismField (update t i c, y) := by
      simpa only [iteratedDeriv_zero] using hj 0
    exact h0.trans (endomorphismField_apply K _))
  exact ((hR.of_le hm).iteratedDeriv_comp_congr (hu.of_le hm).contDiffAt
    (hKs.of_le hm).contDiffAt fun k _ ↦ hj k).trans
      (congrArg (fun v : ℝ → E →L[ℝ] E ↦ iteratedDeriv m v c) (funext hKfix))

variable [IN.Boundaryless] [IsManifold IN ∞ N] [FiniteDimensional ℝ EN] [T2Space N]
  [SigmaCompactSpace N] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- **Relative extension of compatible families with prescribed corner jets.** Let `a φ m` be
prescribed as normal derivatives of order `m` at finitely many coordinate faces `φ`. Suppose that
they are compatible to all orders where two faces meet, and that at each face separately they are
the normal derivatives of a smooth family of `σ`-compatible structures. Let `G` be a smooth family
of `σ`-compatible structures which already has the prescribed derivatives over a neighbourhood `U`
of a closed set `A ⊆ N × M`. Then there is a smooth family of `σ`-compatible structures with all the
prescribed derivatives which is equal to `G` over `A`. -/
theorem exists_compatible_hasFaceJets_eqOn (hΦ : Φ.Finite) (h : FaceJetsCompatible Φ a)
    (hK : ∀ φ ∈ Φ,
      ∃ K : ContMDiffAlmostComplexStructureFamily I M (𝓘(ℝ, ι → ℝ).prod IN) ((ι → ℝ) × N) ⊤,
        (∀ q : ((ι → ℝ) × N) × M,
          (hσ.symplecticFormAt q.2).Compatible (K.almostComplexStructureAt q)) ∧
        HasFaceJets {φ} a K.endomorphismField)
    {G : ContMDiffAlmostComplexStructureFamily I M (𝓘(ℝ, ι → ℝ).prod IN) ((ι → ℝ) × N) ⊤}
    (hG : ∀ q : ((ι → ℝ) × N) × M,
      (hσ.symplecticFormAt q.2).Compatible (G.almostComplexStructureAt q))
    {A U : Set (N × M)} (hA : IsClosed A) (hU : IsOpen U) (hAU : A ⊆ U)
    (hGa : ∀ φ ∈ Φ, ∀ (m : ℕ) (t : ι → ℝ), ∀ y ∈ U, t φ.1 = φ.2 →
      iteratedDeriv m (fun s ↦ G.endomorphismField (update t φ.1 s, y)) φ.2 = a φ m (t, y)) :
    ∃ J : ContMDiffAlmostComplexStructureFamily I M (𝓘(ℝ, ι → ℝ).prod IN) ((ι → ℝ) × N) ⊤,
      (∀ q : ((ι → ℝ) × N) × M,
        (hσ.symplecticFormAt q.2).Compatible (J.almostComplexStructureAt q)) ∧
      HasFaceJets Φ a J.endomorphismField ∧
      ∀ t, ∀ y ∈ A, J.endomorphismField (t, y) = G.endomorphismField (t, y) := by
  obtain ⟨J₀, h₀⟩ := hσ.exists_compatible
  have : Nonempty (ContMDiffAlmostComplexStructureFamily I M (𝓘(ℝ, ι → ℝ).prod IN)
    ((ι → ℝ) × N) ⊤) := ⟨G⟩
  choose! K hKc hKa using hK
  -- First solve the linear problem, for tangent endomorphisms.
  obtain ⟨f, hf, hfa, hfG⟩ := h.exists_contMDiff_tangentEndomorphism_hasFaceJets_eqOn (I := I)
    (IY := IN.prod I) (b := Prod.snd) (K := fun φ ↦ (K φ).endomorphismField) hΦ contMDiff_snd
    (fun φ _ ↦ (K φ).contMDiff_endomorphismField) hKa hA hU hAU G.contMDiff_endomorphismField hGa
  -- At the faces the solution is a compatible structure; retract it nearby.
  let r (q : ((ι → ℝ) × N) × M) : (ι → ℝ) × (N × M) := (q.1.1, (q.1.2, q.2))
  have hr : ContMDiff ((𝓘(ℝ, ι → ℝ).prod IN).prod I) (𝓘(ℝ, ι → ℝ).prod (IN.prod I)) ∞ r :=
    contMDiff_fst.fst.prodMk (contMDiff_fst.snd.prodMk contMDiff_snd)
  obtain ⟨J, hJ, hJf, hJG⟩ := exists_compatible_eventually_eq_compatibleRetraction hσ h₀ hG
    (f := f ∘ r) (hf.comp hr) (F := ⋃ φ ∈ Φ, {q | q.1.1 φ.1 = φ.2})
    (hΦ.isClosed_biUnion fun φ _ ↦ isClosed_eq (by fun_prop) continuous_const) fun q hq ↦ by
      obtain ⟨φ, hφ, hq⟩ := mem_iUnion₂.1 hq
      exact ⟨K φ, hKc φ hφ q, (hfa.apply_eq hφ hq (q.1.2, q.2)).trans
        ((hKa φ hφ).apply_eq rfl hq (q.1.2, q.2)).symm⟩
  refine ⟨J, hJ, hasFaceJets_iff.2 fun φ hφ m t y ht ↦ ?_, fun t y hy ↦
    hJG ((t, y.1), y.2) (hfG t y hy)⟩
  -- Near the face `φ`, the family `J` is the retraction, which has the jets of `K φ`.
  have hfa' := fun k ↦ hasFaceJets_iff.1 hfa φ hφ k t y ht
  have hKa' := fun k ↦ hasFaceJets_iff.1 (hKa φ hφ) φ rfl k t y ht
  have hev : (fun s ↦ J.endomorphismField (update t φ.1 s, y)) =ᶠ[𝓝 φ.2]
      fun s ↦ σ.compatibleRetraction J₀ y.2 (f (update t φ.1 s, y)) := by
    have hc : ContinuousAt (fun s : ℝ ↦ ((update t φ.1 s, y.1), y.2)) φ.2 := by fun_prop
    refine hc.eventually ((eventually_nhdsSet_iff_forall.1 hJf) _ ?_)
    exact mem_iUnion₂.2 ⟨φ, hφ, by simp⟩
  refine (hev.iteratedDeriv_eq m).trans ((iteratedDeriv_compatibleRetraction_comp hσ h₀ (hKc φ hφ)
    ?_ φ.1 φ.2 t y (fun k ↦ (hfa' k).trans (hKa' k).symm) m).trans (hKa' m))
  exact contMDiff_iff_contDiff.1 fun s ↦ (Manifold.contMDiffAt_endomorphism_const_iff (I := I)
    (x := y.2)).1 ((hf.comp ((contDiff_update ∞ t φ.1).contMDiff.prodMk contMDiff_const)) s)

/-- **Compatible families with prescribed corner jets.** Let `a φ m` be prescribed as normal
derivatives of order `m` at finitely many coordinate faces `φ`. If they are compatible to all orders
where two faces meet, and at each face separately they are the normal derivatives of a smooth family
of `σ`-compatible structures, then there is a smooth family of `σ`-compatible structures with all
the prescribed derivatives. -/
theorem exists_compatible_hasFaceJets (hΦ : Φ.Finite) (h : FaceJetsCompatible Φ a)
    (hK : ∀ φ ∈ Φ,
      ∃ K : ContMDiffAlmostComplexStructureFamily I M (𝓘(ℝ, ι → ℝ).prod IN) ((ι → ℝ) × N) ⊤,
        (∀ q : ((ι → ℝ) × N) × M,
          (hσ.symplecticFormAt q.2).Compatible (K.almostComplexStructureAt q)) ∧
        HasFaceJets {φ} a K.endomorphismField) :
    ∃ J : ContMDiffAlmostComplexStructureFamily I M (𝓘(ℝ, ι → ℝ).prod IN) ((ι → ℝ) × N) ⊤,
      (∀ q : ((ι → ℝ) × N) × M,
        (hσ.symplecticFormAt q.2).Compatible (J.almostComplexStructureAt q)) ∧
      HasFaceJets Φ a J.endomorphismField := by
  obtain ⟨J₀, h₀⟩ := hσ.exists_compatible
  -- Without a constraint over `N × M`, any compatible background family will do.
  let G : ContMDiffAlmostComplexStructureFamily I M (𝓘(ℝ, ι → ℝ).prod IN) ((ι → ℝ) × N) ⊤ :=
    const (J₀.toContMDiff ⊤)
  have hG (q : ((ι → ℝ) × N) × M) :
      G.almostComplexStructureAt q = J₀.almostComplexStructureAt q.2 := by
    refine AlmostComplexStructure.toLinearMap_injective ?_
    rw [almostComplexStructureAt_toLinearMap, const_toEndomorphism_apply,
      SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply]
    exact (J₀.almostComplexStructureAt_toLinearMap q.2).symm
  obtain ⟨J, hJ, hJa, -⟩ := exists_compatible_hasFaceJets_eqOn hσ hΦ h hK (G := G)
    (fun q ↦ (hG q).symm ▸ h₀.compatibleAt q.2) isClosed_empty isOpen_empty subset_rfl
    fun _ _ _ _ _ hy ↦ hy.elim
  exact ⟨J, hJ, hJa⟩

omit [IN.Boundaryless] [IsManifold IN ∞ N] [FiniteDimensional ℝ EN] [T2Space N]
  [SigmaCompactSpace N] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [FiniteDimensional ℝ E] in
/-- The normal derivatives of a smooth family of almost complex structures at the coordinate faces
are compatible at the corners. -/
theorem faceJetsCompatible_of_hasFaceJets
    {J : ContMDiffAlmostComplexStructureFamily I M (𝓘(ℝ, ι → ℝ).prod IN) ((ι → ℝ) × N) ⊤}
    (hJ : HasFaceJets Φ a J.endomorphismField) : FaceJetsCompatible Φ a := by
  -- Compatibility concerns one point of `N × M` at a time, where the family is a smooth map into
  -- the endomorphisms of a fixed tangent space.
  refine faceJetsCompatible_iff.2 fun φ hφ ψ hψ hne l m t y ↦ ?_
  have h := (hJ.comp_snd fun _ : ℝ ↦ y).compatible (I := 𝓘(ℝ))
    ((J.contDiff_endomorphismField y).contMDiff.comp contMDiff_fst)
  exact faceJetsCompatible_iff.1 h φ hφ ψ hψ hne l m t 0

/-- **Characterization of the corner jets of compatible families.** Prescribed normal derivatives at
finitely many coordinate faces are those of a smooth family of `σ`-compatible structures exactly
when they are compatible to all orders where two faces meet and are realized by such a family at
each face separately. -/
theorem exists_compatible_hasFaceJets_iff (hΦ : Φ.Finite) :
    (∃ J : ContMDiffAlmostComplexStructureFamily I M (𝓘(ℝ, ι → ℝ).prod IN) ((ι → ℝ) × N) ⊤,
      (∀ q : ((ι → ℝ) × N) × M,
        (hσ.symplecticFormAt q.2).Compatible (J.almostComplexStructureAt q)) ∧
      HasFaceJets Φ a J.endomorphismField) ↔
    FaceJetsCompatible Φ a ∧ ∀ φ ∈ Φ,
      ∃ K : ContMDiffAlmostComplexStructureFamily I M (𝓘(ℝ, ι → ℝ).prod IN) ((ι → ℝ) × N) ⊤,
        (∀ q : ((ι → ℝ) × N) × M,
          (hσ.symplecticFormAt q.2).Compatible (K.almostComplexStructureAt q)) ∧
        HasFaceJets {φ} a K.endomorphismField :=
  ⟨fun ⟨J, hJ, hJa⟩ ↦ ⟨faceJetsCompatible_of_hasFaceJets hJa,
    fun _ hφ ↦ ⟨J, hJ, hJa.mono (singleton_subset_iff.2 hφ)⟩⟩,
    fun h ↦ exists_compatible_hasFaceJets hσ hΦ h.1 h.2⟩

end FaceJets

end ContMDiffAlmostComplexStructureFamily

end TauCeti
