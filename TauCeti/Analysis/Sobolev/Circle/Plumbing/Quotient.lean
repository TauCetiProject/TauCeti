/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.Plumbing.Inverse
public import TauCeti.Analysis.Sobolev.Circle.Plumbing.Smoothing
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.StalkPullback
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.Geometry.Manifold.ContMDiff.Analytic

/-!
# Pullback on the local rings of plumbed nodes

The ambient Hardy neck map with logarithmic data `p(a,t)` evaluates those data at `(xy,t)`.
It induces an isomorphism of ambient holomorphic stalks at the node. For a holomorphic
smoothing function `σ` vanishing at the central parameter, this isomorphism carries the ideal
of `XY - b(σ(t),t)` onto the ideal of `xy - σ(t)`, where `b(a,t) = a exp(F₀ + G₀)`.
Consequently it descends to an isomorphism of the quotient local rings, with the actual
pullback on representatives. This retains the defining ideals, rather than only their
zero sets, and applies to permanent nodes and to smoothing functions of any vanishing order.

These are local-ring statements. They do not assert global Hardy matching or the gluing of
analytic families.

## References

* J. W. Robbin and D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. **8** (2006), 611–699, §§12–15 (Hardy neck maps).
-/

public noncomputable section

open Complex Filter Topology
open scoped Manifold ContDiff

namespace TauCeti.CircleSobolev

open holomorphicStructureSheaf

variable {s : ℝ} {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
  {t : A} {p : ℂ × A → CircleSobolev s ℂ × CircleSobolev s ℂ}

private theorem analyticAt_mul_prod :
    AnalyticAt ℂ (fun w : (ℂ × ℂ) × A ↦ (w.1.1 * w.1.2, w.2)) (0, t) :=
  ((analyticAt_fst.comp analyticAt_fst).mul (analyticAt_snd.comp analyticAt_fst)).prod
    analyticAt_snd

private theorem analyticAt_neckData_mul (hp : AnalyticAt ℂ p (0, t)) :
    AnalyticAt ℂ (fun w : (ℂ × ℂ) × A ↦ p (w.1.1 * w.1.2, w.2)) (0, t) :=
  hp.comp_of_eq analyticAt_mul_prod (by simp)

variable [CompleteSpace A]

/-- Pullback by ambient neck evaluation, as an automorphism of the holomorphic stalk at the
node. The smoothing argument of the moving logarithmic data is the ambient product `xy`. -/
def neckEvaluationStalkEquiv (hp : AnalyticAt ℂ p (0, t)) :
    (holomorphicStructureSheaf 𝓘(ℂ, (ℂ × ℂ) × A) ((ℂ × ℂ) × A)).presheaf.stalk (0, t) ≃+*
      (holomorphicStructureSheaf 𝓘(ℂ, (ℂ × ℂ) × A) ((ℂ × ℂ) × A)).presheaf.stalk (0, t) := by
  let e := neckEvaluationChart (analyticAt_neckData_mul hp)
  have he : e (0, t) = (0, t) := by simp [e]
  exact (RingEquiv.cast (R := fun z : (ℂ × ℂ) × A ↦
    (holomorphicStructureSheaf 𝓘(ℂ, (ℂ × ℂ) × A) ((ℂ × ℂ) × A)).presheaf.stalk z) he.symm).trans
      (stalkPullbackEquiv
        (by
          simp only [e, coe_neckEvaluationChart]
          exact (analyticAt_neckEvaluationWithParameters
            (analyticAt_neckData_mul hp)).eventually_analyticAt.mono
              fun _ h ↦ contMDiffAt_modelSpace_omega_iff_analyticAt.2 h)
        (by simpa only [he] using
          ((analyticAt_neckEvaluationChart_symm
            (analyticAt_neckData_mul hp)).eventually_analyticAt.mono
            fun _ h ↦ contMDiffAt_modelSpace_omega_iff_analyticAt.2 h))
        ((e.open_source.eventually_mem (node_mem_neckEvaluationChart_source _)).mono
          fun _ hw ↦ e.left_inv hw)
        ((e.open_target.eventually_mem (e.map_source (node_mem_neckEvaluationChart_source _))).mono
          fun _ hw ↦ e.right_inv hw))

/-- On function germs, the stalk automorphism is composition with ambient neck evaluation. -/
theorem toFilterGerm_neckEvaluationStalkEquiv (hp : AnalyticAt ℂ p (0, t))
    {g : (holomorphicStructureSheaf 𝓘(ℂ, (ℂ × ℂ) × A)
      ((ℂ × ℂ) × A)).presheaf.stalk (0, t)} {G : (ℂ × ℂ) × A → ℂ}
    (hg : toFilterGerm 𝓘(ℂ, (ℂ × ℂ) × A) ((ℂ × ℂ) × A) (0, t) (𝓝 (0, t)) le_rfl g = G) :
    toFilterGerm 𝓘(ℂ, (ℂ × ℂ) × A) ((ℂ × ℂ) × A) (0, t) (𝓝 (0, t)) le_rfl
      (neckEvaluationStalkEquiv hp g) =
        (G ∘ neckEvaluationWithParameters (fun w : (ℂ × ℂ) × A ↦
          p (w.1.1 * w.1.2, w.2)) : (ℂ × ℂ) × A → ℂ) := by
  unfold neckEvaluationStalkEquiv
  rw [RingEquiv.trans_apply, toFilterGerm_stalkPullbackEquiv,
    toFilterGerm_ringEquivCast _ hg, Germ.coe_compTendsto,
    coe_neckEvaluationChart]

/-- On function germs, the inverse stalk automorphism is composition with the inverse ambient
neck chart. -/
theorem toFilterGerm_neckEvaluationStalkEquiv_symm (hp : AnalyticAt ℂ p (0, t))
    {g : (holomorphicStructureSheaf 𝓘(ℂ, (ℂ × ℂ) × A)
      ((ℂ × ℂ) × A)).presheaf.stalk (0, t)} {G : (ℂ × ℂ) × A → ℂ}
    (hg : toFilterGerm 𝓘(ℂ, (ℂ × ℂ) × A) ((ℂ × ℂ) × A) (0, t) (𝓝 (0, t)) le_rfl g = G) :
    toFilterGerm 𝓘(ℂ, (ℂ × ℂ) × A) ((ℂ × ℂ) × A) (0, t) (𝓝 (0, t)) le_rfl
      ((neckEvaluationStalkEquiv hp).symm g) =
        (G ∘ (neckEvaluationChart (t := t)
          (p := fun w : (ℂ × ℂ) × A ↦ p (w.1.1 * w.1.2, w.2))
          (by exact analyticAt_neckData_mul hp)).symm :
          (ℂ × ℂ) × A → ℂ) := by
  unfold neckEvaluationStalkEquiv
  rw [RingEquiv.symm_trans_apply]
  -- Mathlib has no rewrite lemma for the inverse of RingEquiv.cast; its definition is
  -- the cast along the reverse equality, so expose that transport before using the germ API.
  change toFilterGerm _ _ _ _ _
    (RingEquiv.cast (R := fun z : (ℂ × ℂ) × A ↦
      (holomorphicStructureSheaf 𝓘(ℂ, (ℂ × ℂ) × A) ((ℂ × ℂ) × A)).presheaf.stalk z)
      (by simp) _) = _
  apply toFilterGerm_ringEquivCast
  rw [toFilterGerm_stalkPullbackEquiv_symm, hg, Germ.coe_compTendsto]

/-- Ambient neck pullback fixes every germ pulled back from the additional parameter. -/
theorem neckEvaluationStalkEquiv_eq_of_base (hp : AnalyticAt ℂ p (0, t))
    {g : (holomorphicStructureSheaf 𝓘(ℂ, (ℂ × ℂ) × A)
      ((ℂ × ℂ) × A)).presheaf.stalk (0, t)} {G : A → ℂ}
    (hg : toFilterGerm 𝓘(ℂ, (ℂ × ℂ) × A) ((ℂ × ℂ) × A) (0, t) (𝓝 (0, t)) le_rfl g =
      (G ∘ Prod.snd : (ℂ × ℂ) × A → ℂ)) : neckEvaluationStalkEquiv hp g = g := by
  apply toFilterGerm_nhds_injective (0, t)
  rw [toFilterGerm_neckEvaluationStalkEquiv hp hg, hg]
  congr 1
  funext w
  simp [Function.comp_def]

variable (hp : AnalyticAt ℂ p (0, t)) {σ : A → ℂ}
  (hσ : AnalyticAt ℂ σ t) (hσ0 : σ t = 0)
  {g h : (holomorphicStructureSheaf 𝓘(ℂ, (ℂ × ℂ) × A)
    ((ℂ × ℂ) × A)).presheaf.stalk (0, t)}
  (hg : toFilterGerm 𝓘(ℂ, (ℂ × ℂ) × A) ((ℂ × ℂ) × A) (0, t) (𝓝 (0, t)) le_rfl g =
    (fun w : (ℂ × ℂ) × A ↦ w.1.1 * w.1.2 - σ w.2))
  (hh : toFilterGerm 𝓘(ℂ, (ℂ × ℂ) × A) ((ℂ × ℂ) × A) (0, t) (𝓝 (0, t)) le_rfl h =
    (fun w : (ℂ × ℂ) × A ↦ w.1.1 * w.1.2 - (neckSmoothingMap p (σ w.2, w.2)).1))

include hσ hσ0 hg hh in
/-- Neck pullback carries the target node ideal onto the source node ideal, including its
multiplicity. The smoothing function need only be holomorphic and vanish at the central
parameter; no nonzero derivative or other nondegeneracy is required. -/
theorem map_span_neckEvaluationStalkEquiv :
    (Ideal.span {h}).map (neckEvaluationStalkEquiv hp).toRingHom = Ideal.span {g} := by
  obtain ⟨u, hu, hu0, hfactor⟩ := exists_analyticAt_neckSmoothingMap_sub_mul hp hσ hσ0
  let m : (ℂ × ℂ) × A → ℂ × A := fun w ↦ (w.1.1 * w.1.2, w.2)
  have hm : AnalyticAt ℂ m (0, t) := analyticAt_mul_prod
  have hm0 : m (0, t) = (0, t) := by simp [m]
  obtain ⟨k, hk⟩ := exists_toFilterGerm_eq_of_analyticAt
    (hu.comp_of_eq hm hm0)
  have hunit : IsUnit k := by
    apply (isUnit_stalk_iff 𝓘(ℂ, (ℂ × ℂ) × A) ((ℂ × ℂ) × A) k).mpr
    rw [eval_eq_of_toFilterGerm_eq (hk _ le_rfl),
      Function.comp_apply, hm0, hu0]
    exact exp_ne_zero _
  have heq : neckEvaluationStalkEquiv hp h = g * k := by
    apply toFilterGerm_nhds_injective (0, t)
    rw [toFilterGerm_neckEvaluationStalkEquiv hp hh, map_mul, hg, hk _ le_rfl,
      ← Germ.coe_mul, Germ.coe_eq]
    filter_upwards [hm.continuousAt.tendsto.eventually (hm0.symm ▸ hfactor)] with w hw
    simpa only [Function.comp_apply, neckEvaluationWithParameters_apply,
      neckEvaluation_fst_mul_snd, neckSmoothingMap_apply, Pi.mul_apply, m] using hw
  rw [Ideal.map_span, Set.image_singleton, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, heq, Ideal.span_singleton_mul_right_unit hunit]

/-- The isomorphism of node quotient local rings induced by the ambient Hardy neck map.
It is pullback from `XY = b(σ(t),t)` to `xy = σ(t)` and fixes germs from the parameter. -/
def neckEvaluationQuotientEquiv :
    (holomorphicStructureSheaf 𝓘(ℂ, (ℂ × ℂ) × A) ((ℂ × ℂ) × A)).presheaf.stalk (0, t) ⧸
      Ideal.span {h} ≃+*
    (holomorphicStructureSheaf 𝓘(ℂ, (ℂ × ℂ) × A) ((ℂ × ℂ) × A)).presheaf.stalk (0, t) ⧸
      Ideal.span {g} :=
  Ideal.quotientEquiv _ _ (neckEvaluationStalkEquiv hp)
    (map_span_neckEvaluationStalkEquiv hp hσ hσ0 hg hh).symm

/-- On an ambient germ representative, the quotient isomorphism is the actual neck pullback. -/
@[simp]
theorem neckEvaluationQuotientEquiv_mk
    (k : (holomorphicStructureSheaf 𝓘(ℂ, (ℂ × ℂ) × A)
      ((ℂ × ℂ) × A)).presheaf.stalk (0, t)) :
    neckEvaluationQuotientEquiv hp hσ hσ0 hg hh (Ideal.Quotient.mk _ k) =
      Ideal.Quotient.mk (Ideal.span {g}) (neckEvaluationStalkEquiv hp k) :=
  Ideal.quotientEquiv_mk _ _ _ _ k

/-- The inverse quotient map is induced by inverse ambient pullback. -/
@[simp]
theorem neckEvaluationQuotientEquiv_symm_mk
    (k : (holomorphicStructureSheaf 𝓘(ℂ, (ℂ × ℂ) × A)
      ((ℂ × ℂ) × A)).presheaf.stalk (0, t)) :
    (neckEvaluationQuotientEquiv hp hσ hσ0 hg hh).symm (Ideal.Quotient.mk _ k) =
      Ideal.Quotient.mk (Ideal.span {h}) ((neckEvaluationStalkEquiv hp).symm k) :=
  Ideal.quotientEquiv_symm_mk _ _ _ _ k

end TauCeti.CircleSobolev
