/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.ProdUnion
public import TauCeti.Geometry.Manifold.Orientation.TopForm.Pullback
public import TauCeti.Geometry.Symplectic.Manifold.Moser.Path
public import TauCeti.Geometry.Symplectic.Manifold.Prod
import TauCeti.Geometry.Symplectic.MixedWedge

/-!
# Relative Moser deformation to a product form on a product of surfaces

Let `σ` and `τ` be area forms on two surfaces `M` and `N`, and `ω = pr₁^*σ + pr₂^*τ` the product
form on `M × N` (`TauCeti.SmoothTwoForm.prod`). Let `β` be a two-form on `M × N` which is positive
on both coordinate planes at every point: `β((v, 0), (v', 0)) > 0` whenever `σ(v, v') > 0`, and
`β((0, w), (0, w')) > 0` whenever `τ(w, w') > 0`; and suppose `β ∧ β > 0` on the quadruples
`((v, 0), (v', 0), (0, w), (0, w'))` of the product orientation. These are the conditions met by
the pullback `β = F'^* ω` of the product form along the diffeomorphism `F'` of `S² × S²` built
from the two rulings by holomorphic spheres in Gromov's recognition of the standard symplectic
`ℝ⁴` and `S² × S²`, after its relative adjustment near the two cap spheres.

**The mixed-wedge path.** By the four-dimensional mixed-wedge lemma
(`ContinuousAlternatingMap.nondegenerate_of_mem_segment`), every form `ω + s (β - ω)` with
`s ∈ [0, 1]` is nondegenerate (`TauCeti.SmoothTwoForm.isNondegenerate_prod_add_smul_sub`), and it
is symplectic when `σ`, `τ` and `β` are closed
(`TauCeti.SmoothTwoForm.isSymplectic_prod_add_smul_sub`).

**Moser's argument relative to the caps.** Suppose moreover that `M` and `N` are compact, that
`β - ω = dα` is exact, and that `β = ω` on an open set `U` without first de Rham cohomology. Then
`α` is closed on `U`, so it is exact there, and subtracting the differential of a cut-off
primitive (`TauCeti.exists_eventuallyEq_mextDerivₗ_of_forall_mem_mextDeriv_eq_zero`) makes it
vanish near any closed `K ⊆ U` without changing `dα`. Moser's theorem along the path relative to
`K` (`TauCeti.SmoothTwoForm.exists_diffeomorph_eventually_fix_mpullback_eq`) then gives a
diffeomorphism `φ` with `φ^* β = ω` which fixes every point near `K`
(`TauCeti.SmoothTwoForm.exists_diffeomorph_eventually_fix_mpullback_eq_prod`).

**The square of a pullback.** For `β = F'^* ω` with `F'` a diffeomorphism, the condition on `β ∧ β`
follows from the others when `M` and `N` are connected and `F'^* ω = ω` at a single point. Then `F'`
preserves the symplectic orientation of `ω` at that point, hence at every point
(`Diffeomorph.exists_pos_mpullback_eq_smul`), so `(F'^* ω)²` is a positive multiple of `ω²`
everywhere, and `ω²` takes the value `2 σ(v, v') τ(w, w')` on the quadruples above
(`TauCeti.SmoothTwoForm.mpullback_prod_wedgePow_two_pos`).

For the cap neighbourhood `U = (D × N) ∪ (M × D')` of simply connected open sets `D ⊆ M` and
`D' ⊆ N` in simply connected `M` and `N`, such as discs about `∞` in `S²`, the first cohomology of
`U` vanishes (`TauCeti.subsingleton_deRhamCohomology_one_prod_univ_sup_univ_prod`). So a
diffeomorphism `F'` of `M × N` whose pullback `F'^* ω` is positive on both coordinate planes, is
cohomologous to `ω` and agrees with `ω` on `U`, with `D` or `D'` nonempty, is corrected to the
symplectomorphism `F' ∘ φ` of `ω`, which equals `F'` near the smaller caps `(C × N) ∪ (M × C')`
for closed `C ⊆ D`, `C' ⊆ D'`
(`TauCeti.SmoothTwoForm.exists_mpullback_eq_prod_eventually_eq_of_caps`). Exactness of
`F'^* ω - ω` is a hypothesis here: it is the equality of the de Rham classes of `F'^* ω` and `ω`.

## Main results

* `TauCeti.SmoothTwoForm.isNondegenerate_prod_add_smul_sub`: the mixed-wedge path from the product
  form to `β` is nondegenerate.
* `TauCeti.SmoothTwoForm.isSymplectic_prod_add_smul_sub`: it is a path of symplectic forms when
  `σ`, `τ` and `β` are closed.
* `TauCeti.SmoothTwoForm.mpullback_prod_wedgePow_two_pos`: the pullback of the product form along
  a diffeomorphism fixing it at one point of a connected product has positive square.
* `TauCeti.SmoothTwoForm.exists_diffeomorph_eventually_fix_mpullback_eq_prod`: Moser's theorem
  along this path, relative to a closed subset of an open set without first cohomology on which
  `β` is the product form.
* `TauCeti.SmoothTwoForm.exists_mpullback_eq_prod_eventually_eq_of_caps`: the symplectomorphism
  agreeing near the caps with a diffeomorphism whose pullback of the product form is positive on
  both coordinate planes, cohomologous to the product form and equal to it on the caps.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, proof of Theorem 9.4.7 (the mixed-wedge path and the
  relative Moser argument near the two cap spheres).
* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. 82 (1985),
  307–347, §0.3.C.
-/

public section

open Set Filter TopologicalSpace Module
open scoped Manifold Topology ContDiff

namespace TauCeti.SmoothTwoForm

variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {σ : SmoothTwoForm I M} {τ : SmoothTwoForm J N} {β : SmoothTwoForm (I.prod J) (M × N)}

/-- The product form at `p` pairs tangent vectors of the two factors trivially, and is positive
on the pairs `((v, 0), (v', 0))` and `((0, w), (0, w'))` on which `σ` and `τ` are positive. -/
private theorem prod_apply_cross_and_pos (p : M × N) {v v' : TangentSpace I p.1}
    {w w' : TangentSpace J p.2} (hv : 0 < σ.eval₂ p.1 v v') (hw : 0 < τ.eval₂ p.2 w w') :
    (∀ (a : TangentSpace I p.1) (d : TangentSpace J p.2),
      (σ.prod τ).val p (![(a, 0), (0, d)] : Fin 2 → TangentSpace (I.prod J) p) = 0) ∧
      0 < (σ.prod τ).val p (![(v, 0), (v', 0)] : Fin 2 → TangentSpace (I.prod J) p) ∧
      0 < (σ.prod τ).val p (![(0, w), (0, w')] : Fin 2 → TangentSpace (I.prod J) p) := by
  -- `eval₂ φ p a b = φ_p ![a, b]`, and the product form is evaluated by `eval₂_prod_mk`.
  have e (a b : TangentSpace (I.prod J) p) : (σ.prod τ).eval₂ p a b = (σ.prod τ).val p ![a, b] :=
    SmoothBundleForm.eval₂_apply _ p a b
  refine ⟨fun a d ↦ (e ..).symm.trans ((eval₂_prod_mk σ τ p a 0 0 d).trans ?_), ?_, ?_⟩
  · rw [SmoothBundleForm.eval₂_zero_right, SmoothBundleForm.eval₂_zero_left, add_zero]
  · refine hv.trans_eq (((eval₂_prod_mk σ τ p v v' 0 0).trans ?_).symm.trans (e ..))
    rw [SmoothBundleForm.eval₂_zero_right, add_zero]
  · refine hw.trans_eq (((eval₂_prod_mk σ τ p 0 0 w w').trans ?_).symm.trans (e ..))
    rw [SmoothBundleForm.eval₂_zero_left, zero_add]

/-- **The mixed-wedge path on a product of surfaces is nondegenerate.** Let `σ` and `τ` be
nondegenerate two-forms on surfaces `M` and `N`, and `β` a two-form on `M × N` which is positive on
both coordinate planes, with positive square on the quadruples `((v, 0), (v', 0), (0, w), (0, w'))`
of the product orientation. Then every form `ω + s (β - ω)` with `s ∈ [0, 1]` on the segment from
the product form `ω = pr₁^*σ + pr₂^*τ` to `β` is nondegenerate. -/
theorem isNondegenerate_prod_add_smul_sub (hE : finrank ℝ E = 2) (hF : finrank ℝ F = 2)
    (hσ : σ.IsNondegenerate) (hτ : τ.IsNondegenerate)
    (hβ₁ : ∀ (p : M × N) (v v' : TangentSpace I p.1), 0 < σ.eval₂ p.1 v v' →
      0 < β.eval₂ p (v, 0) (v', 0))
    (hβ₂ : ∀ (p : M × N) (w w' : TangentSpace J p.2), 0 < τ.eval₂ p.2 w w' →
      0 < β.eval₂ p (0, w) (0, w'))
    (hβ : ∀ (p : M × N) (v v' : TangentSpace I p.1) (w w' : TangentSpace J p.2),
      0 < σ.eval₂ p.1 v v' → 0 < τ.eval₂ p.2 w w' →
      0 < (β.val p).wedgePow 2
        (![(v, 0), (v', 0), (0, w), (0, w')] : Fin 4 → TangentSpace (I.prod J) p))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (σ.prod τ + s • (β - σ.prod τ)).IsNondegenerate := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_eq_succ hF
  have : Nontrivial E := nontrivial_of_finrank_eq_succ hE
  have : Nontrivial F := nontrivial_of_finrank_eq_succ hF
  rw [isNondegenerate_iff_separatingLeft]
  intro p u hu
  obtain ⟨v, v', hv⟩ := hσ.exists_pos_eval₂ p.1
  obtain ⟨w, w', hw⟩ := hτ.exists_pos_eval₂ p.2
  -- `TangentSpace (I.prod J) p` is the model space `E × F` by definition
  have : FiniteDimensional ℝ (TangentSpace (I.prod J) p) :=
    inferInstanceAs (FiniteDimensional ℝ (E × F))
  have h4 : finrank ℝ (TangentSpace (I.prod J) p) = 4 :=
    (finrank_prod (R := ℝ) (M := E) (M' := F)).trans (by rw [hE, hF])
  -- The product form pairs the two coordinate planes trivially and is positive on each.
  obtain ⟨hcross, hω₁, hω₂⟩ := prod_apply_cross_and_pos p hv hw
  -- The value of the path at `p` lies on the segment between the values of `ω` and `β`.
  have hseg : (σ.prod τ + s • (β - σ.prod τ)).val p ∈ segment ℝ ((σ.prod τ).val p) (β.val p) := by
    refine ⟨1 - s, s, by linarith [hs.2], hs.1, by ring, ?_⟩
    simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sub, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply]
    module
  -- The hypotheses of the linear mixed-wedge lemma are read through `eval₂ φ p a b = φ_p ![a, b]`.
  have e (φ : SmoothTwoForm (I.prod J) (M × N)) (a b : TangentSpace (I.prod J) p) :
      φ.eval₂ p a b = φ.val p ![a, b] :=
    SmoothBundleForm.eval₂_apply φ p a b
  exact ContinuousAlternatingMap.nondegenerate_of_mem_segment h4 (hcross v w) (hcross v w')
    (hcross v' w) (hcross v' w') hω₁ hω₂ ((hβ₁ p v v' hv).trans_eq (e ..))
    ((hβ₂ p w w' hw).trans_eq (e ..)) (hβ p v v' w w' hv hw) hseg u fun z ↦ (e ..).symm.trans (hu z)

/-- **The mixed-wedge path on a product of surfaces is symplectic.** Let `σ` and `τ` be
symplectic forms on surfaces `M` and `N`, and `β` a closed two-form on `M × N` which is positive on
both coordinate planes, with positive square on the quadruples `((v, 0), (v', 0), (0, w), (0, w'))`
of the product orientation. Then every form `ω + s (β - ω)` with `s ∈ [0, 1]` on the segment from
the product form `ω = pr₁^*σ + pr₂^*τ` to `β` is symplectic. -/
theorem isSymplectic_prod_add_smul_sub (hE : finrank ℝ E = 2) (hF : finrank ℝ F = 2)
    (hσ : σ.IsSymplectic) (hτ : τ.IsSymplectic) (hβc : β.IsClosed)
    (hβ₁ : ∀ (p : M × N) (v v' : TangentSpace I p.1), 0 < σ.eval₂ p.1 v v' →
      0 < β.eval₂ p (v, 0) (v', 0))
    (hβ₂ : ∀ (p : M × N) (w w' : TangentSpace J p.2), 0 < τ.eval₂ p.2 w w' →
      0 < β.eval₂ p (0, w) (0, w'))
    (hβ : ∀ (p : M × N) (v v' : TangentSpace I p.1) (w w' : TangentSpace J p.2),
      0 < σ.eval₂ p.1 v v' → 0 < τ.eval₂ p.2 w w' →
      0 < (β.val p).wedgePow 2
        (![(v, 0), (v', 0), (0, w), (0, w')] : Fin 4 → TangentSpace (I.prod J) p))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (σ.prod τ + s • (β - σ.prod τ)).IsSymplectic := by
  have hω := isClosed_prod hσ.isClosed hτ.isClosed
  exact ⟨hω.add ((hβc.sub hω).smul s), isNondegenerate_prod_add_smul_sub hE hF
    hσ.isNondegenerate hτ.isNondegenerate hβ₁ hβ₂ hβ hs⟩

/-- **A diffeomorphism fixing the product form at one point pulls back a form of positive square.**
Let `σ` and `τ` be nondegenerate two-forms on connected surfaces `M` and `N`, with product form
`ω = pr₁^*σ + pr₂^*τ`, and let `F'` be a diffeomorphism of `M × N` with `F'^* ω = ω` at one point.
Then `(F'^* ω)²` is positive on the quadruples `((v, 0), (v', 0), (0, w), (0, w'))` of the product
orientation at every point: `F'` preserves the symplectic orientation of `ω` at that point, hence
everywhere, so `(F'^* ω)²` is a positive multiple of `ω²`. -/
theorem mpullback_prod_wedgePow_two_pos [PreconnectedSpace M] [PreconnectedSpace N]
    (hE : finrank ℝ E = 2) (hF : finrank ℝ F = 2) (hσ : σ.IsNondegenerate)
    (hτ : τ.IsNondegenerate) (F' : (M × N) ≃ₘ⟮I.prod J, I.prod J⟯ (M × N)) {p₀ : M × N}
    (hp₀ : (SmoothForm.mpullback F' F'.contMDiff (σ.prod τ)).val p₀ = (σ.prod τ).val p₀)
    (p : M × N) {v v' : TangentSpace I p.1} {w w' : TangentSpace J p.2}
    (hv : 0 < σ.eval₂ p.1 v v') (hw : 0 < τ.eval₂ p.2 w w') :
    0 < ((SmoothForm.mpullback F' F'.contMDiff (σ.prod τ)).val p).wedgePow 2
      (![(v, 0), (v', 0), (0, w), (0, w')] : Fin 4 → TangentSpace (I.prod J) p) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_eq_succ hF
  have h4 : finrank ℝ (E × F) = 2 * 2 :=
    (finrank_prod (R := ℝ) (M := E) (M' := F)).trans (by rw [hE, hF])
  set β : SmoothTwoForm (I.prod J) (M × N) := SmoothForm.mpullback F' F'.contMDiff (σ.prod τ)
  have hω := hσ.prod hτ
  -- `F'` pulls the volume form of `ω` back to that of `β`, which is the volume form of `ω` at `p₀`.
  have hpb : mpullback (I.prod J) (I.prod J) F' ((σ.prod τ).volumeForm 2).val =
      (β.volumeForm 2).val := mpullback_volumeForm (SmoothForm.coe_mpullback ..).symm
  have hΩ := ((σ.prod τ).volumeForm 2).isSmoothForm.of_le (bot_le : (0 : ℕ∞ω) ≤ ∞)
  obtain ⟨c, hc, hcp⟩ := F'.exists_pos_mpullback_eq_smul (by simp) h4 h4 hΩ
    (hω.volumeForm_apply_ne_zero h4) hΩ (hω.volumeForm_apply_ne_zero h4) one_pos
    (x₀ := p₀) (by rw [hpb, one_smul, volumeForm_apply, volumeForm_apply, hp₀]) p
  rw [hpb, volumeForm_apply, volumeForm_apply, smul_comm] at hcp
  have hsq : (β.val p).wedgePow 2 = c • ((σ.prod τ).val p).wedgePow 2 :=
    smul_right_injective _ (by positivity) hcp
  -- The square of `ω` is `2 σ(v, v') τ(w, w')` on the quadruple.
  obtain ⟨hcross, hω₁, hω₂⟩ := prod_apply_cross_and_pos p hv hw
  rw [hsq, _root_.smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.wedgePow_two_apply_of_cross_eq_zero (hcross v w) (hcross v w')
      (hcross v' w) (hcross v' w')]
  positivity

variable [I.Boundaryless] [J.Boundaryless] [T2Space M] [T2Space N] [CompactSpace M]
  [CompactSpace N]

/-- **Moser's theorem along the mixed-wedge path, relative to a set.** Let `σ` and `τ` be
symplectic forms on compact boundaryless surfaces `M` and `N`, and `β` a two-form on `M × N` which
is positive on both coordinate planes, with positive square on the quadruples
`((v, 0), (v', 0), (0, w), (0, w'))` of the product orientation, and which differs from the product
form `ω = pr₁^*σ + pr₂^*τ` by an exact form, `β - ω = dα`. Suppose that `β = ω` on an open set `U`
without first de Rham cohomology, and let `K ⊆ U` be closed. Then there is a diffeomorphism `φ` of
`M × N` which fixes every point near `K` and pulls `β` back to `ω`. -/
theorem exists_diffeomorph_eventually_fix_mpullback_eq_prod (hE : finrank ℝ E = 2)
    (hF : finrank ℝ F = 2) (hσ : σ.IsSymplectic) (hτ : τ.IsSymplectic)
    {α : SmoothForm (I.prod J) (M × N) ℝ 1} (hα : (β - σ.prod τ).val = mextDeriv α.val)
    (hβ₁ : ∀ (p : M × N) (v v' : TangentSpace I p.1), 0 < σ.eval₂ p.1 v v' →
      0 < β.eval₂ p (v, 0) (v', 0))
    (hβ₂ : ∀ (p : M × N) (w w' : TangentSpace J p.2), 0 < τ.eval₂ p.2 w w' →
      0 < β.eval₂ p (0, w) (0, w'))
    (hβ : ∀ (p : M × N) (v v' : TangentSpace I p.1) (w w' : TangentSpace J p.2),
      0 < σ.eval₂ p.1 v v' → 0 < τ.eval₂ p.2 w w' →
      0 < (β.val p).wedgePow 2
        (![(v, 0), (v', 0), (0, w), (0, w')] : Fin 4 → TangentSpace (I.prod J) p))
    {U : Opens (M × N)} (hU : Subsingleton (deRhamCohomology (I.prod J) U 1))
    (hβU : ∀ p ∈ U, β.val p = (σ.prod τ).val p) {K : Set (M × N)} (hK : IsClosed K)
    (hKU : K ⊆ U) :
    ∃ φ : (M × N) ≃ₘ⟮I.prod J, I.prod J⟯ (M × N),
      (∀ᶠ p in 𝓝ˢ K, φ p = p) ∧ SmoothForm.mpullback φ φ.contMDiff β = σ.prod τ := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_eq_succ hF
  have hβc : β.IsClosed :=
    (isClosed_prod hσ.isClosed hτ.isClosed).of_mextDeriv_eq_sub (β := α) hα.symm
  exact exists_diffeomorph_eventually_fix_mpullback_eq (σ.prod τ) β hα
    (fun s hs ↦ isSymplectic_prod_add_smul_sub hE hF hσ hτ hβc hβ₁ hβ₂ hβ hs) hU hβU hK hKU

/-- **The symplectomorphism agreeing with a diffeomorphism near the caps.** Let `σ` and `τ` be
symplectic forms on simply connected compact boundaryless surfaces `M` and `N`, with product form
`ω = pr₁^*σ + pr₂^*τ`, let `D ⊆ M` and `D' ⊆ N` be simply connected open sets, not both empty, and
let `F'` be a diffeomorphism of `M × N` whose pullback `F'^* ω` is positive on both coordinate
planes, differs from `ω` by an exact form, and equals `ω` on the caps `(D × N) ∪ (M × D')`. Then for
closed `C ⊆ D` and `C' ⊆ D'` there is a symplectomorphism `G` of `ω` which equals `F'` near the
smaller caps `(C × N) ∪ (M × C')`. The square of `F'^* ω` is positive on the quadruples
`((v, 0), (v', 0), (0, w), (0, w'))` of the product orientation by
`TauCeti.SmoothTwoForm.mpullback_prod_wedgePow_two_pos`, since `F'^* ω = ω` on the caps. -/
theorem exists_mpullback_eq_prod_eventually_eq_of_caps [SimplyConnectedSpace M]
    [SimplyConnectedSpace N] (hE : finrank ℝ E = 2) (hF : finrank ℝ F = 2) (hσ : σ.IsSymplectic)
    (hτ : τ.IsSymplectic) (F' : (M × N) ≃ₘ⟮I.prod J, I.prod J⟯ (M × N))
    {α : SmoothForm (I.prod J) (M × N) ℝ 1}
    (hα : (SmoothForm.mpullback F' F'.contMDiff (σ.prod τ) - σ.prod τ).val = mextDeriv α.val)
    (hβ₁ : ∀ (p : M × N) (v v' : TangentSpace I p.1), 0 < σ.eval₂ p.1 v v' →
      0 < (SmoothForm.mpullback F' F'.contMDiff (σ.prod τ)).eval₂ p (v, 0) (v', 0))
    (hβ₂ : ∀ (p : M × N) (w w' : TangentSpace J p.2), 0 < τ.eval₂ p.2 w w' →
      0 < (SmoothForm.mpullback F' F'.contMDiff (σ.prod τ)).eval₂ p (0, w) (0, w'))
    {D : Opens M} {D' : Opens N} (hD : IsSimplyConnected (D : Set M))
    (hD' : IsSimplyConnected (D' : Set N)) (hDD' : (D : Set M).Nonempty ∨ (D' : Set N).Nonempty)
    (hF'D : ∀ p : M × N, p.1 ∈ D ∨ p.2 ∈ D' →
      (SmoothForm.mpullback F' F'.contMDiff (σ.prod τ)).val p = (σ.prod τ).val p)
    {C : Set M} {C' : Set N} (hC : IsClosed C) (hC' : IsClosed C') (hCD : C ⊆ D)
    (hCD' : C' ⊆ D') :
    ∃ G : (M × N) ≃ₘ⟮I.prod J, I.prod J⟯ (M × N),
      SmoothForm.mpullback G G.contMDiff (σ.prod τ) = σ.prod τ ∧
        ∀ᶠ p in 𝓝ˢ (C ×ˢ univ ∪ univ ×ˢ C'), G p = F' p := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_eq_succ hF
  -- A point of the caps, where `F'^* ω = ω`, makes `F'` preserve the symplectic orientation.
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : M × N, p₀.1 ∈ D ∨ p₀.2 ∈ D' := by
    obtain ⟨x, hx⟩ | ⟨y, hy⟩ := hDD'
    · exact ⟨(x, Classical.arbitrary N), .inl hx⟩
    · exact ⟨(Classical.arbitrary M, y), .inr hy⟩
  have hβ (p : M × N) (v v' : TangentSpace I p.1) (w w' : TangentSpace J p.2)
      (hv : 0 < σ.eval₂ p.1 v v') (hw : 0 < τ.eval₂ p.2 w w') :=
    mpullback_prod_wedgePow_two_pos hE hF hσ.isNondegenerate hτ.isNondegenerate F' (hF'D p₀ hp₀)
      p hv hw
  obtain ⟨φ, hfix, hφ⟩ := exists_diffeomorph_eventually_fix_mpullback_eq_prod hE hF hσ hτ hα hβ₁
    hβ₂ hβ (subsingleton_deRhamCohomology_one_prod_univ_sup_univ_prod hD hD')
    (fun p hp ↦ hF'D p (by simpa using hp))
    ((hC.prod isClosed_univ).union (isClosed_univ.prod hC'))
    (union_subset_union (prod_mono hCD le_rfl) (prod_mono le_rfl hCD'))
  refine ⟨φ.trans F', by rw [SmoothForm.mpullback_trans, hφ], ?_⟩
  filter_upwards [hfix] with p hp
  rw [Diffeomorph.coe_trans, Function.comp_apply, hp]

end TauCeti.SmoothTwoForm
