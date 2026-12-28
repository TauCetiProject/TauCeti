/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import TauCeti.Data.ENat.Monoid
public import TauCeti.Geometry.Diffeomorphism.Group
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.Diffeomorph.Endomorphism
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# Pulling back almost complex structures along diffeomorphisms

A `Cʳ` diffeomorphism `h : M → N` pulls a `Cⁿ` almost complex structure `J` on `N` back to a
`Cⁿ` structure whenever `n + 1 ≤ r`. Both regularity orders range over `ℕ∞`; continuous
structures and the smooth endpoint are included. This sufficient condition accounts for the
coordinate derivative in the formula; no optimality counterexample is asserted here.

The pulled-back almost complex structure is

`(h^* J)_x = (dh_x)⁻¹ ∘ J_(h x) ∘ dh_x`

on `M` (`TauCeti.ContMDiffAlmostComplexStructure.pullback h J hnr`). The native smooth
pullback is its infinite-order specialization. It is characterized by making every
differential of `h` complex linear, `dh_x ((h^* J)_x v) = J_(h x) (dh_x v)`
(`TauCeti.SmoothAlmostComplexStructure.mfderiv_pullback_apply`), that is, `h` is pseudoholomorphic
from `h^* J` to `J` (`TauCeti.SmoothAlmostComplexStructure.isPseudoholomorphic_pullback`). Pulling
back is contravariantly functorial. At the smooth endpoint, it carries structures tamed by,
invariant under, or compatible with a two-form `σ` on `N` to structures with the same relation to
`h^* σ`. These are special cases of the corresponding facts for pullbacks of forms along
arbitrary pseudoholomorphic maps `u`, with injective derivative for tameness, which hold because
`du` intertwines the two structures.

For a symplectomorphism `φ` of `(M, σ)` this gives the structure `φ^* J` that a time-dependent
family of almost complex structures on a mapping torus has to reach after one turn of the seam
`(t + 1, x) ∼ (t, φ x)`.

## Main definitions

* `TauCeti.ContMDiffAlmostComplexStructure.pullback h J hnr`: finite-order pullback.
* `TauCeti.SmoothAlmostComplexStructure.pullback h J`: its smooth specialization.

## Main results

* `TauCeti.ContMDiffAlmostComplexStructure.mfderiv_pullback_apply`: `dh ∘ h^* J = J ∘ dh`.
* `TauCeti.ContMDiffAlmostComplexStructure.eq_pullback_iff`: uniqueness of the structure making
  the differential complex linear.
* `TauCeti.ContMDiffAlmostComplexStructure.pullback_refl`,
  `TauCeti.ContMDiffAlmostComplexStructure.pullback_trans`: contravariant functoriality.
* `TauCeti.ContMDiffAlmostComplexStructure.contMDiff_pullback_family`: fixed-coordinate
  pullback preserves joint `Cⁿ` parameter and base-point regularity.
* `TauCeti.ContMDiffAlmostComplexStructure.contMDiff_pullback_family_of_contMDiff`: so does
  pullback along a family of `Cʳ` diffeomorphisms `h q` such that `h q x` and `(h q)⁻¹ y` are
  jointly `Cʳ` in the parameter and the point.
* `TauCeti.ContMDiffAlmostComplexStructure.ofLE_pullback`,
  `TauCeti.ContMDiffAlmostComplexStructure.pullback_neg`: regularity downgrade and negation.
* The corresponding `TauCeti.SmoothAlmostComplexStructure` theorems are the infinite-order
  specializations of these results.
* `Diffeomorph.pullback_neg`: smooth almost complex structure pullback commutes with negation.
* `TauCeti.SmoothAlmostComplexStructure.pullback_mul`,
  `TauCeti.SmoothAlmostComplexStructure.pullback_one`: pullback is a right action of the group of
  self-diffeomorphisms.
* `TauCeti.SmoothAlmostComplexStructure.eq_pullback_iff_isPseudoholomorphic`: `h^* J` is the
  only structure for which `h` is pseudoholomorphic into `J`.
* `TauCeti.SmoothAlmostComplexStructure.isPseudoholomorphic_comp_iff`: `h ∘ u` is
  `J`-holomorphic exactly when `u` is `h^* J`-holomorphic.
* `TauCeti.SmoothAlmostComplexStructure.pullback_zpow_pullback_of_semiconj`: a diffeomorphism
  conjugating `φ` to `ψ` intertwines the pullbacks along their powers.
* `TauCeti.SmoothTwoForm.Invariant.mpullback`, `TauCeti.SmoothTwoForm.Tames.mpullback`,
  `TauCeti.SmoothTwoForm.Compatible.mpullback`: invariance, tameness and compatibility pull back
  along pseudoholomorphic maps, with injective derivative for tameness.
* `TauCeti.SmoothTwoForm.Tames.pullback`, `TauCeti.SmoothTwoForm.Invariant.pullback`,
  `TauCeti.SmoothTwoForm.Compatible.pullback`: tameness, invariance and compatibility pass to
  the pullbacks of the form and of the structure.
* `TauCeti.SmoothTwoForm.tames_pullback_symm_iff`: a diffeomorphism preserving `Ω` maps the
  structures tamed by `Ω` onto themselves.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 2.2 (the action `J ↦ φ^* J` of symplectomorphisms on compatible almost complex
  structures).
-/

public noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothTwoForm

section Pseudoholomorphic

variable {E H M E' H' M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {j : SmoothAlmostComplexStructure I' M'} {u : M' → M}

/-- **Invariance pulls back along pseudoholomorphic maps.** If `σ` is invariant under `J` and `u`
is pseudoholomorphic for `j` and `J`, then `u^* σ` is invariant under `j`. -/
theorem Invariant.mpullback (hσ : σ.Invariant J) (hu : ContMDiff I' I ∞ u)
    (hJ : IsPseudoholomorphic j J u) : Invariant (SmoothForm.mpullback u hu σ) j :=
  invariant_iff.2 fun x v w ↦ by
    rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback,
      (hJ.isPseudoholomorphicAt x).mfderiv_apply_commute,
      (hJ.isPseudoholomorphicAt x).mfderiv_apply_commute, invariant_iff.1 hσ]

/-- **Tameness pulls back along pseudoholomorphic immersions.** If `σ` tames `J` and `u` is
pseudoholomorphic for `j` and `J` with injective derivative at every point, then `u^* σ` tames
`j`. -/
theorem Tames.mpullback (hσ : σ.Tames J) (hu : ContMDiff I' I ∞ u)
    (hJ : IsPseudoholomorphic j J u) (hinj : ∀ x, Function.Injective (mfderiv I' I u x)) :
    Tames (SmoothForm.mpullback u hu σ) j :=
  tames_iff.2 fun x v hv ↦ by
    rw [SmoothForm.eval₂_mpullback, (hJ.isPseudoholomorphicAt x).mfderiv_apply_commute]
    exact tames_iff.1 hσ _ _ fun h ↦ hv (hinj x (h.trans (map_zero _).symm))

/-- **Compatibility pulls back along pseudoholomorphic immersions.** If `σ` is compatible with `J`
and `u` is pseudoholomorphic for `j` and `J` with injective derivative at every point, then `u^* σ`
is compatible with `j`. -/
theorem Compatible.mpullback (hσ : σ.Compatible J) (hu : ContMDiff I' I ∞ u)
    (hJ : IsPseudoholomorphic j J u) (hinj : ∀ x, Function.Injective (mfderiv I' I u x)) :
    Compatible (SmoothForm.mpullback u hu σ) j :=
  ⟨hσ.invariant.mpullback hu hJ, hσ.tames.mpullback hu hJ hinj⟩

end Pseudoholomorphic

end SmoothTwoForm

variable {E H M E' H' N E'' H'' P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold I'' ∞ P]

namespace ContMDiffAlmostComplexStructure

variable {n m r : ℕ∞}

private def pullbackEndomorphism (h : M ≃ₘ^r⟮I, I'⟯ N)
    (J : ContMDiffAlmostComplexStructure I' n N) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  (mfderiv I I' h x).inverse ∘L J.toEndomorphism (h x) ∘L mfderiv I I' h x

private theorem contMDiff_pullbackEndomorphism_family
    (h : M ≃ₘ^r⟮I, I'⟯ N) (hnr : n + 1 ≤ r)
    {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
    {IQ : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q]
    {J : Q → ContMDiffAlmostComplexStructure I' n N}
    (hJ : ContMDiff (IQ.prod I') (I'.prod 𝓘(ℝ, E' →L[ℝ] E')) n
      (fun q : Q × N ↦ TotalSpace.mk' (E' →L[ℝ] E')
        (E := fun y : N ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y) q.2
        ((J q.1).toEndomorphism q.2))) :
    ContMDiff (IQ.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun q : Q × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        (pullbackEndomorphism h (J q.1) q.2)) := fun q ↦
  h.contMDiffAt_of_mfderiv_apply_eq (m := (n : ℕ∞ω)) (by exact_mod_cast hnr) (g := id)
    (A := fun q ↦ pullbackEndomorphism h (J q)) (B := fun q ↦ (J q).toEndomorphism)
    (p := q.1) (x := q.2) (.of_forall fun _ _ ↦ (h.isInvertible_mfderiv
      (ENat.coe_ne_zero_of_add_one_le hnr)).self_apply_inverse _) contMDiffAt_id (hJ _)

/-- The pullback `h^* J`, with `(h^* J)_x = (dh_x)⁻¹ ∘ J_(h x) ∘ dh_x`, of a `Cⁿ`
structure along a `Cʳ` diffeomorphism with `n + 1 ≤ r`. -/
def pullback (h : M ≃ₘ^r⟮I, I'⟯ N) (J : ContMDiffAlmostComplexStructure I' n N)
    (hnr : n + 1 ≤ r) : ContMDiffAlmostComplexStructure I n M where
  toEndomorphism := ⟨pullbackEndomorphism h J,
    (contMDiff_pullbackEndomorphism_family h hnr (IQ := I) (J := fun _ : M ↦ J)
      (J.toEndomorphism.contMDiff.comp contMDiff_snd)).comp
        (contMDiff_id.prodMk contMDiff_id)⟩
  square_neg x := by
    ext v
    have hinv := h.isInvertible_mfderiv (x := x) (ENat.coe_ne_zero_of_add_one_le hnr)
    simp [pullbackEndomorphism, hinv.self_apply_inverse, hinv.inverse_apply_self]

variable (h : M ≃ₘ^r⟮I, I'⟯ N) (J : ContMDiffAlmostComplexStructure I' n N)
  (hnr : n + 1 ≤ r)

/-- The pullback at `x` is `(dh_x)⁻¹ ∘ J_(h x) ∘ dh_x`. -/
theorem pullback_apply (x : M) (v : TangentSpace I x) :
    pullback h J hnr x v =
      (mfderiv I I' h x).inverse (J (h x) (mfderiv I I' h x v)) := (rfl)

/-- The finite-order pullback endomorphism is conjugation by the actual differential. -/
theorem pullback_toEndomorphism (x : M) :
    (pullback h J hnr).toEndomorphism x =
      (h.mfderivToContinuousLinearEquiv
        (ENat.coe_ne_zero_of_add_one_le hnr) x).symm.conjContinuousAlgEquiv
          (J.toEndomorphism (h x)) := by
  have he : (h.mfderivToContinuousLinearEquiv (ENat.coe_ne_zero_of_add_one_le hnr) x :
      TangentSpace I x →L[ℝ] TangentSpace I' (h x)) = mfderiv I I' h x :=
    Diffeomorph.mfderivToContinuousLinearEquiv_coe h _
  ext v
  simp only [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply,
    ContinuousLinearEquiv.symm_symm]
  refine (pullback_apply h J hnr x v).trans ?_
  rw [← he, ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.coe_coe]

/-- The differential of the coordinate change intertwines the pulled-back structure. -/
@[simp]
theorem mfderiv_pullback_apply (x : M) (v : TangentSpace I x) :
    mfderiv I I' h x (pullback h J hnr x v) = J (h x) (mfderiv I I' h x v) :=
  (h.isInvertible_mfderiv (ENat.coe_ne_zero_of_add_one_le hnr)).self_apply_inverse _

/-- The pullback is characterized by the intertwining identity at every tangent vector. -/
theorem eq_pullback_iff {K : ContMDiffAlmostComplexStructure I n M} :
    K = pullback h J hnr ↔ ∀ (x : M) (v : TangentSpace I x),
      mfderiv I I' h x (K x v) = J (h x) (mfderiv I I' h x v) := by
  refine ⟨fun hK x v ↦ hK ▸ mfderiv_pullback_apply h J hnr x v, fun hK ↦ ?_⟩
  ext x v
  have hinv := h.isInvertible_mfderiv (x := x) (ENat.coe_ne_zero_of_add_one_le hnr)
  rw [pullback_apply, ← hK, hinv.inverse_apply_self]

/-- Fixed-coordinate pullback preserves the joint `Cⁿ` regularity of a parameter family. -/
theorem contMDiff_pullback_family {EQ HQ Q : Type*} [NormedAddCommGroup EQ]
    [NormedSpace ℝ EQ] [TopologicalSpace HQ] {IQ : ModelWithCorners ℝ EQ HQ}
    [TopologicalSpace Q] [ChartedSpace HQ Q]
    {J : Q → ContMDiffAlmostComplexStructure I' n N}
    (hJ : ContMDiff (IQ.prod I') (I'.prod 𝓘(ℝ, E' →L[ℝ] E')) n
      (fun q : Q × N ↦ TotalSpace.mk' (E' →L[ℝ] E')
        (E := fun y : N ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y) q.2
        ((J q.1).toEndomorphism q.2))) :
    ContMDiff (IQ.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun q : Q × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        ((pullback h (J q.1) hnr).toEndomorphism q.2)) :=
  contMDiff_pullbackEndomorphism_family h hnr hJ

/-- Pullback along a family of `Cʳ` diffeomorphisms `h q : M → N`, such that `h q x` and
`(h q)⁻¹ y` are jointly `Cʳ`, of a jointly `Cⁿ` family of structures `J q` on `N`, is a jointly
`Cⁿ` family of structures on `M` when `n + 1 ≤ r`. -/
theorem contMDiff_pullback_family_of_contMDiff {EQ HQ Q : Type*} [NormedAddCommGroup EQ]
    [NormedSpace ℝ EQ] [TopologicalSpace HQ] {IQ : ModelWithCorners ℝ EQ HQ}
    [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold IQ r Q]
    {h : Q → M ≃ₘ^r⟮I, I'⟯ N} (hh : ContMDiff (IQ.prod I) I' r fun q : Q × M ↦ h q.1 q.2)
    (hh' : ContMDiff (IQ.prod I') I r fun q : Q × N ↦ (h q.1).symm q.2) (hnr : n + 1 ≤ r)
    {J : Q → ContMDiffAlmostComplexStructure I' n N}
    (hJ : ContMDiff (IQ.prod I') (I'.prod 𝓘(ℝ, E' →L[ℝ] E')) n
      (fun q : Q × N ↦ TotalSpace.mk' (E' →L[ℝ] E')
        (E := fun y : N ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y) q.2
        ((J q.1).toEndomorphism q.2))) :
    ContMDiff (IQ.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun q : Q × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        ((pullback (h q.1) (J q.1) hnr).toEndomorphism q.2)) := by
  -- On total spaces, the pulled back structure is `T(h q)⁻¹ ∘ J q ∘ T(h q)`.
  rw [TauCeti.contMDiff_hom_bundle_prod_iff]
  have hJ' := (TauCeti.contMDiff_hom_bundle_prod_iff _).1 hJ
  have hnr' : (n : ℕ∞ω) + 1 ≤ r := by exact_mod_cast hnr
  have ht := ContMDiff.contMDiff_tangentMap_family (f := fun q x ↦ h q x) hh hnr'
  have hti := ContMDiff.contMDiff_tangentMap_family (f := fun q y ↦ (h q).symm y) hh' hnr'
  refine (hti.comp (contMDiff_fst.prodMk (hJ'.comp (contMDiff_fst.prodMk ht)))).congr
    fun p ↦ ?_
  exact ((h p.1).tangentMap_symm_mk (ENat.coe_ne_zero_of_add_one_le hnr) p.2.proj _).symm

/-- Pullback preserves identity maps at every structure order, including zero. -/
@[simp]
theorem pullback_refl (K : ContMDiffAlmostComplexStructure I n M) (hnr : n + 1 ≤ r) :
    pullback (Diffeomorph.refl I M r) K hnr = K := by
  refine ((eq_pullback_iff _ K hnr).2 fun x v ↦ ?_).symm
  simp only [Diffeomorph.coe_refl, mfderiv_id]
  -- The tangent-space base is `id x`; reducing it also exposes the identity CLM applications.
  rfl

/-- Pullback is contravariantly functorial at finite regularity. -/
theorem pullback_trans (g : N ≃ₘ^r⟮I', I''⟯ P)
    (L : ContMDiffAlmostComplexStructure I'' n P) :
    pullback (h.trans g) L hnr = pullback h (pullback g L hnr) hnr := by
  refine ((eq_pullback_iff _ L hnr).2 fun x v ↦ ?_).symm
  have hchain (w : TangentSpace I x) :
      mfderiv I I'' (h.trans g) x w = mfderiv I' I'' g (h x) (mfderiv I I' h x w) :=
    mfderiv_comp_apply x (g.mdifferentiable (ENat.coe_ne_zero_of_add_one_le hnr) (h x))
      (h.mdifferentiable (ENat.coe_ne_zero_of_add_one_le hnr) x) w
  rw [hchain, hchain, mfderiv_pullback_apply, mfderiv_pullback_apply]
  -- The remaining fibre base `(h.trans g) x` reduces to `g (h x)` through the bundled coercion.
  rfl

/-- Forgetting structure regularity commutes with pullback. -/
@[simp]
theorem ofLE_pullback (hmn : m ≤ n) :
    (pullback h J hnr).ofLE hmn =
      pullback h (J.ofLE hmn) (by
        calc
          m + 1 ≤ n + 1 := add_le_add hmn le_rfl
          _ ≤ r := hnr) := by
  ext x v
  rw [ofLE_apply, pullback_apply, pullback_apply, ofLE_apply]

/-- Negating a structure commutes with finite-order pullback. -/
@[simp]
theorem pullback_neg : pullback h (-J) hnr = -(pullback h J hnr) := by
  ext x v
  simp [pullback_apply]

end ContMDiffAlmostComplexStructure

namespace SmoothAlmostComplexStructure

/-- Smooth pullback is the infinite-order specialization of finite-regularity pullback. -/
def pullback (h : M ≃ₘ⟮I, I'⟯ N) (J : SmoothAlmostComplexStructure I' N) :
    SmoothAlmostComplexStructure I M :=
  (ContMDiffAlmostComplexStructure.pullback h (J.toContMDiff ⊤) (by simp)).toSmooth

variable (h : M ≃ₘ⟮I, I'⟯ N) (J : SmoothAlmostComplexStructure I' N)

/-- The pullback at `x` is `(dh_x)⁻¹ ∘ J_(h x) ∘ dh_x`. -/
theorem pullback_apply (x : M) (v : TangentSpace I x) :
    pullback h J x v = (mfderiv I I' h x).inverse (J (h x) (mfderiv I I' h x v)) := by
  rw [pullback, ContMDiffAlmostComplexStructure.toSmooth_apply,
    ContMDiffAlmostComplexStructure.pullback_apply, toContMDiff_apply]

/-- The endomorphism of `T_x M` underlying `h^* J` is the conjugate of `J_(h x)` by the
linear equivalence `dh_x`. -/
theorem pullback_toEndomorphism (x : M) :
    (pullback h J).toEndomorphism x =
      (h.mfderivToContinuousLinearEquiv (by simp) x).symm.conjContinuousAlgEquiv
        (J.toEndomorphism (h x)) := by
  simpa only [pullback, ContMDiffAlmostComplexStructure.toSmooth_toEndomorphism,
    toContMDiff_toEndomorphism_apply] using
      ContMDiffAlmostComplexStructure.pullback_toEndomorphism h (J.toContMDiff ⊤) (by simp) x

/-- The differentials of `h` are complex linear from `h^* J` to `J`. -/
@[simp]
theorem mfderiv_pullback_apply (x : M) (v : TangentSpace I x) :
    mfderiv I I' h x (pullback h J x v) = J (h x) (mfderiv I I' h x v) := by
  simpa only [pullback, ContMDiffAlmostComplexStructure.toSmooth_apply, toContMDiff_apply]
    using ContMDiffAlmostComplexStructure.mfderiv_pullback_apply h (J.toContMDiff ⊤)
      (by simp) x v

/-- A diffeomorphism is pseudoholomorphic from the pulled-back structure to the original one. -/
theorem isPseudoholomorphic_pullback : IsPseudoholomorphic (pullback h J) J h :=
  isPseudoholomorphic_iff.2 fun x ↦
    isPseudoholomorphicAt_of_hasMFDerivAt ((h.mdifferentiable (by simp)) x).hasMFDerivAt
      (mfderiv_pullback_apply h J x)

/-- Pulling back a family of smooth almost complex structures on `N`, depending smoothly on a
parameter in a manifold `Q`, along a diffeomorphism `h : M → N` gives a family of almost complex
structures on `M` depending smoothly on the parameter: `(q, x) ↦ (h^* J_q)_x` is a smooth section
of the tangent endomorphism bundle along the projection `Q × M → M`. -/
theorem contMDiff_pullback_family {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
    [TopologicalSpace HQ] {IQ : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q]
    {J : Q → SmoothAlmostComplexStructure I' N}
    (hJ : ContMDiff (IQ.prod I') (I'.prod 𝓘(ℝ, E' →L[ℝ] E')) ∞
      (fun q : Q × N ↦ TotalSpace.mk' (E' →L[ℝ] E')
        (E := fun y : N ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y) q.2
        ((J q.1).toEndomorphism q.2))) :
    ContMDiff (IQ.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : Q × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        ((pullback h (J q.1)).toEndomorphism q.2)) := by
  simpa only [pullback, ContMDiffAlmostComplexStructure.toSmooth_toEndomorphism] using
    ContMDiffAlmostComplexStructure.contMDiff_pullback_family h (by simp) (IQ := IQ)
      (J := fun q => (J q).toContMDiff ⊤) (by
        simpa only [toContMDiff_toEndomorphism_apply] using hJ)

/-- Pulling back a smooth family of smooth almost complex structures `J q` on `N` along a family
of diffeomorphisms `h q : M → N` such that `h q x` and `(h q)⁻¹ y` are jointly smooth gives a
smooth family of almost complex structures on `M`: `(q, x) ↦ ((h q)^* J_q)_x` is a smooth section
of the tangent endomorphism bundle along the projection `Q × M → M`. -/
theorem contMDiff_pullback_family_of_contMDiff {EQ HQ Q : Type*} [NormedAddCommGroup EQ]
    [NormedSpace ℝ EQ] [TopologicalSpace HQ] {IQ : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q]
    [ChartedSpace HQ Q] [IsManifold IQ ∞ Q] {h : Q → M ≃ₘ⟮I, I'⟯ N}
    (hh : ContMDiff (IQ.prod I) I' ∞ fun q : Q × M ↦ h q.1 q.2)
    (hh' : ContMDiff (IQ.prod I') I ∞ fun q : Q × N ↦ (h q.1).symm q.2)
    {J : Q → SmoothAlmostComplexStructure I' N}
    (hJ : ContMDiff (IQ.prod I') (I'.prod 𝓘(ℝ, E' →L[ℝ] E')) ∞
      (fun q : Q × N ↦ TotalSpace.mk' (E' →L[ℝ] E')
        (E := fun y : N ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y) q.2
        ((J q.1).toEndomorphism q.2))) :
    ContMDiff (IQ.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : Q × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        ((pullback (h q.1) (J q.1)).toEndomorphism q.2)) := by
  simpa only [pullback, ContMDiffAlmostComplexStructure.toSmooth_toEndomorphism] using
    ContMDiffAlmostComplexStructure.contMDiff_pullback_family_of_contMDiff hh hh' (by simp)
      (IQ := IQ) (J := fun q => (J q).toContMDiff ⊤) (by
        simpa only [toContMDiff_toEndomorphism_apply] using hJ)

/-- Smooth-to-finite regularity conversion commutes with pullback. -/
@[simp]
theorem toContMDiff_pullback (n : ℕ∞) :
    (pullback h J).toContMDiff n =
      ContMDiffAlmostComplexStructure.pullback h (J.toContMDiff n) (by simp) := by
  ext x v
  rw [toContMDiff_apply, pullback_apply, ContMDiffAlmostComplexStructure.pullback_apply,
    toContMDiff_apply]

/-- Negating a smooth almost complex structure commutes with pullback. -/
@[simp]
theorem _root_.Diffeomorph.pullback_neg (h : M ≃ₘ⟮I, I'⟯ N)
    (J : SmoothAlmostComplexStructure I' N) : pullback h (-J) = -pullback h J := by
  ext x v
  simp only [pullback_apply, neg_apply, map_neg]

/-- The pullback `h^* J` is the only almost complex structure on `M` for which every
differential of `h` is complex linear into `J`. -/
theorem eq_pullback_iff {K : SmoothAlmostComplexStructure I M} :
    K = pullback h J ↔
      ∀ (x : M) (v : TangentSpace I x),
        mfderiv I I' h x (K x v) = J (h x) (mfderiv I I' h x v) := by
  have hinj := (ContMDiffAlmostComplexStructure.smoothEquiv (I := I) (M := M)).symm.injective
  rw [← hinj.eq_iff]
  simpa only [ContMDiffAlmostComplexStructure.smoothEquiv_symm_apply,
    toContMDiff_pullback, toContMDiff_apply] using
      ContMDiffAlmostComplexStructure.eq_pullback_iff h (J.toContMDiff ⊤) (by simp)
        (K := K.toContMDiff ⊤)

/-- Pulling back along the identity does nothing. -/
@[simp]
theorem pullback_refl (K : SmoothAlmostComplexStructure I M) :
    pullback (Diffeomorph.refl I M ∞) K = K := by
  simpa only [pullback, toContMDiff_toSmooth] using
    congrArg ContMDiffAlmostComplexStructure.toSmooth
      (ContMDiffAlmostComplexStructure.pullback_refl (K.toContMDiff ⊤) (by simp))

/-- Pulling back is contravariantly functorial: `(g ∘ h)^* J = h^* (g^* J)`. -/
theorem pullback_trans (g : N ≃ₘ⟮I', I''⟯ P) (J : SmoothAlmostComplexStructure I'' P) :
    pullback (h.trans g) J = pullback h (pullback g J) := by
  apply (ContMDiffAlmostComplexStructure.smoothEquiv (I := I) (M := M)).symm.injective
  simpa only [ContMDiffAlmostComplexStructure.smoothEquiv_symm_apply,
    toContMDiff_pullback] using
    ContMDiffAlmostComplexStructure.pullback_trans h (by simp) g
      (J.toContMDiff ⊤)

/-- Pulling back along a product of self-diffeomorphisms pulls back along each factor in turn:
`(f * g)^* K = g^* (f^* K)`. -/
theorem pullback_mul (f g : M ≃ₘ⟮I, I⟯ M) (K : SmoothAlmostComplexStructure I M) :
    pullback (f * g) K = pullback g (pullback f K) := by
  rw [Diffeomorph.mul_def, pullback_trans]

/-- Pulling back along the identity element `1` of the diffeomorphism group does nothing. -/
@[simp]
theorem pullback_one (K : SmoothAlmostComplexStructure I M) : pullback 1 K = K := by
  rw [Diffeomorph.one_def, pullback_refl]

/-- Pulling back along `h` and then along its inverse does nothing. -/
@[simp]
theorem pullback_symm_pullback (K : SmoothAlmostComplexStructure I' N) :
    pullback h.symm (pullback h K) = K := by
  rw [← pullback_trans, Diffeomorph.symm_trans_self, pullback_refl]

/-- Pulling back along the inverse of `h` and then along `h` does nothing. -/
@[simp]
theorem pullback_pullback_symm (K : SmoothAlmostComplexStructure I M) :
    pullback h (pullback h.symm K) = K := by
  rw [← pullback_trans, Diffeomorph.self_trans_symm, pullback_refl]

variable {h J} in
/-- If `h` pulls `J` back to `K`, then its inverse pulls `K` back to `J`. -/
theorem pullback_symm_eq_of_pullback_eq {K : SmoothAlmostComplexStructure I M}
    (hJK : pullback h J = K) : pullback h.symm K = J := by
  rw [← hJK, pullback_symm_pullback]

/-- The pullback `h^* J` is the only almost complex structure on `M` for which the diffeomorphism
`h` is pseudoholomorphic into `J`. -/
theorem eq_pullback_iff_isPseudoholomorphic {K : SmoothAlmostComplexStructure I M} :
    K = pullback h J ↔ IsPseudoholomorphic K J h := by
  rw [eq_pullback_iff, isPseudoholomorphic_iff]
  exact forall_congr' fun x ↦ (isPseudoholomorphicAt_iff_mfderiv.trans
    (and_iff_right ((h.mdifferentiable (by simp)) x))).symm

/-- **Composing with a diffeomorphism.** A map `u` into `M` composed with a diffeomorphism
`h : M → N` is pseudoholomorphic into `J` exactly when `u` is pseudoholomorphic into the pullback
`h^* J`. -/
theorem isPseudoholomorphic_comp_iff {EC HC C : Type*} [NormedAddCommGroup EC]
    [NormedSpace ℝ EC] [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC} [TopologicalSpace C]
    [ChartedSpace HC C] [IsManifold IC ∞ C] {j : SmoothAlmostComplexStructure IC C} {u : C → M} :
    IsPseudoholomorphic j J (h ∘ u) ↔ IsPseudoholomorphic j (pullback h J) u := by
  refine ⟨fun hu ↦ ?_, (isPseudoholomorphic_pullback h J).comp⟩
  -- The inverse of `h` is pseudoholomorphic from `J` back to `h^* J`.
  have hinv := isPseudoholomorphic_pullback h.symm (pullback h J)
  rw [pullback_symm_pullback] at hinv
  have hu' : ⇑h.symm ∘ (⇑h ∘ u) = u := funext fun x ↦ h.symm_apply_apply (u x)
  simpa only [hu'] using hinv.comp hu

/-- If `h` conjugates the self-diffeomorphism `φ` of `M` to the self-diffeomorphism `ψ` of `N`,
then pulling back along `h` intertwines pulling back along the powers `φ ^ k` and `ψ ^ k`:
`(φ ^ k)^* (h^* K) = h^* ((ψ ^ k)^* K)`. -/
theorem pullback_zpow_pullback_of_semiconj {φ : M ≃ₘ⟮I, I⟯ M} {ψ : N ≃ₘ⟮I', I'⟯ N}
    (hφψ : Function.Semiconj h φ ψ) (k : ℤ) (K : SmoothAlmostComplexStructure I' N) :
    pullback (φ ^ k) (pullback h K) = pullback h (pullback (ψ ^ k) K) := by
  have htrans : (φ ^ k).trans h = h.trans (ψ ^ k) :=
    Diffeomorph.ext fun x ↦ by simp [hφψ.diffeomorph_zpow_right k x]
  rw [← pullback_trans, ← pullback_trans, htrans]

end SmoothAlmostComplexStructure

namespace ContMDiffAlmostComplexStructure

/-- Infinite-order pullback agrees with the native smooth pullback under smooth conversion. -/
@[simp]
theorem toSmooth_pullback (h : M ≃ₘ⟮I, I'⟯ N)
    (J : ContMDiffAlmostComplexStructure I' ⊤ N) :
    (pullback h J (by simp)).toSmooth = SmoothAlmostComplexStructure.pullback h J.toSmooth := by
  ext x v
  rw [toSmooth_apply, pullback_apply, SmoothAlmostComplexStructure.pullback_apply,
    toSmooth_apply]

end ContMDiffAlmostComplexStructure

namespace SmoothTwoForm

variable {σ : SmoothTwoForm I' N} {J : SmoothAlmostComplexStructure I' N}

/-- If `σ` tames `J`, then `h^* σ` tames `h^* J`. -/
theorem Tames.pullback (hJ : σ.Tames J) (h : M ≃ₘ⟮I, I'⟯ N) :
    SmoothTwoForm.Tames (SmoothForm.mpullback h h.contMDiff σ) (J.pullback h) :=
  hJ.mpullback h.contMDiff (SmoothAlmostComplexStructure.isPseudoholomorphic_pullback h J)
    fun _ ↦ (h.isInvertible_mfderiv (by simp)).injective

/-- If `σ` is invariant under `J`, then `h^* σ` is invariant under `h^* J`. -/
theorem Invariant.pullback (hJ : σ.Invariant J) (h : M ≃ₘ⟮I, I'⟯ N) :
    SmoothTwoForm.Invariant (SmoothForm.mpullback h h.contMDiff σ) (J.pullback h) :=
  hJ.mpullback h.contMDiff (SmoothAlmostComplexStructure.isPseudoholomorphic_pullback h J)

/-- If `σ` is compatible with `J`, then `h^* σ` is compatible with `h^* J`. -/
theorem Compatible.pullback (hJ : σ.Compatible J) (h : M ≃ₘ⟮I, I'⟯ N) :
    SmoothTwoForm.Compatible (SmoothForm.mpullback h h.contMDiff σ) (J.pullback h) :=
  ⟨hJ.invariant.pullback h, hJ.tames.pullback h⟩

/-- **Symplectomorphisms act on tame structures.** A self-diffeomorphism `φ` of `M` preserving
`Ω` pushes the almost complex structures tamed by `Ω` forward to structures tamed by `Ω`, and
back: `Ω` tames `φ_* K = (φ⁻¹)^* K` exactly when it tames `K`. -/
theorem tames_pullback_symm_iff {Ω : SmoothTwoForm I M} {φ : M ≃ₘ⟮I, I⟯ M}
    (hφ : φ ∈ SmoothForm.diffeomorphStabilizer Ω) {K : SmoothAlmostComplexStructure I M} :
    Ω.Tames (K.pullback φ.symm) ↔ Ω.Tames K := by
  have hφ' : φ⁻¹ ∈ SmoothForm.diffeomorphStabilizer Ω := inv_mem hφ
  rw [Diffeomorph.inv_def, SmoothForm.mem_diffeomorphStabilizer] at hφ'
  rw [SmoothForm.mem_diffeomorphStabilizer] at hφ
  refine ⟨fun hK ↦ ?_, fun hK ↦ hφ' ▸ hK.pullback φ.symm⟩
  -- Pulling back along `φ` undoes the pushforward.
  simpa only [hφ, SmoothAlmostComplexStructure.pullback_pullback_symm] using hK.pullback φ

end SmoothTwoForm

end TauCeti
