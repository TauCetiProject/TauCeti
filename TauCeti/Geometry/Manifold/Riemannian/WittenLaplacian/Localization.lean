/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Integral

/-!
# The IMS localization formula for the Witten Laplacian on manifolds

Witten's analytic proof of the Morse inequalities localizes the quadratic form of the Witten
Laplacian `Δ_t = d_t^* d_t + d_t d_t^*` (`TauCeti.wittenLaplacian`) of a function `f` near the
critical points of `f` as `t → ∞`. The tool is the **IMS localization formula** (after Ismagilov,
Morgan and Sigal): for smooth functions `Jₐ`, indexed by a finite type, with `∑ₐ Jₐ² = 1`,

`∑ₐ Jₐ Δ_t (Jₐ α) = Δ_t α + (∑ₐ |grad Jₐ|²) α`

at every point (`TauCeti.sum_smul_wittenLaplacian_funSMulₗ_apply`). Integrated against a compactly
supported form `α`, it splits the quadratic form of `Δ_t` along the partition of unity, at the cost
of the potential `∑ₐ |grad Jₐ|²`, which does not depend on `t`:

`∑ₐ ∫_M ⟨Δ_t (Jₐ α), Jₐ α⟩ vol = ∫_M ⟨Δ_t α, α⟩ vol + ∫_M (∑ₐ |grad Jₐ|²) |α|² vol`

(`TauCeti.sum_integralTopForm_inner_wittenLaplacian_funSMulₗ`). When `∑ₐ |grad Jₐ|² ≤ C`, the
quadratic form of `Δ_t` at `α` is therefore at least the sum of those at the pieces `Jₐ α`, minus
`C ∫_M |α|² vol` (`TauCeti.sum_integralTopForm_inner_wittenLaplacian_funSMulₗ_le`). The pieces may
then be estimated separately: near a critical point by a harmonic-oscillator model, and away from
the critical points by the potential `t² |df|²`. This is the manifold form of the Euclidean formula
`TauCeti.sum_smul_euclideanWittenLaplacian_smul_apply`.

The formula holds for the Laplacian `δD + Dδ` (`TauCeti.SmoothForm.laplacian`) of any pair of
operators satisfying the Leibniz rules of `d` and `d^*`,

`D (g φ) = dg ∧ φ + g Dφ`, `δ (g β) = g δβ - ι_(grad g) β`,

in every degree, including degree `0` and the top degree, where only one of the two composites is
present (`TauCeti.SmoothForm.sum_smul_laplacian_funSMulₗ_apply`). The Hodge pair `(d, d^*)` and the
Witten pair `(d_t, d_t^*)` both satisfy them (`TauCeti.SmoothForm.mextDerivₗ_funSMulₗ`,
`TauCeti.SmoothForm.codifferential_funSMulₗ`, `TauCeti.wittenExtDerivₗ_funSMulₗ`,
`TauCeti.wittenCodifferential_funSMulₗ`). The proof is the commutator computation: by the Leibniz
rules, `[D, g] = dg ∧ ·` and `[δ, g] = -ι_(grad g)` are zeroth-order operators, and

`g (δD + Dδ)(g α) = g² (δD + Dδ) α + δ(g (dg ∧ α)) - D(g ι_(grad g) α) - g ι_(grad g) Dα
  + g (dg ∧ δα) + (ι_(grad g) (dg ∧ α) + dg ∧ ι_(grad g) α)`.

Summed over a partition by squares, the four middle terms vanish, because `∑ₐ Jₐ (dJₐ ∧ φ)` and
`∑ₐ Jₐ ι_(grad Jₐ) β` are halves of the corresponding terms for the function `∑ₐ Jₐ² = 1`; this
follows from the Leibniz rules alone. The last term is `|grad g|² α` by the Koszul identity
`TauCeti.SmoothForm.extDerivWedgeₗ_gradInteriorₗ_add_apply`.

## Main results

* `TauCeti.SmoothForm.sum_smul_laplacian_funSMulₗ_apply`: the IMS formula for the Laplacian of a
  pair satisfying the Leibniz rules of `d` and `d^*`.
* `TauCeti.sum_smul_wittenLaplacian_funSMulₗ_apply`: the IMS formula for the Witten Laplacian, at
  every point.
* `TauCeti.sum_integralTopForm_inner_wittenLaplacian_funSMulₗ`: its integrated form for compactly
  supported forms.
* `TauCeti.sum_integralTopForm_inner_wittenLaplacian_funSMulₗ_le`: the resulting lower bound for
  the quadratic form of `Δ_t` when the potential `∑ₐ |grad Jₐ|²` is bounded.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692,
  Section 2.
* H. L. Cycon, R. G. Froese, W. Kirsch and B. Simon, *Schrödinger Operators*, Springer, 1987,
  Theorem 3.2 (the IMS localization formula) and Chapter 11 (Witten's proof of the Morse
  inequalities).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff RealInnerProductSpace

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m k l : ℕ} {ι : Type*} [Fintype ι] {J : ι → C^∞⟮I, M; ℝ⟯}

namespace SmoothForm

variable {D : ∀ k, SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ (k + 1)}
  {δ : ∀ {k l : ℕ}, k + 1 + l = m → SmoothForm I M ℝ (k + 1) →ₗ[ℝ] SmoothForm I M ℝ k}

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Multiplying twice by the members of a partition by squares, `∑ₐ Jₐ² = 1`, and summing gives
back the form: `∑ₐ Jₐ (Jₐ φ) = φ`. -/
private theorem sum_funSMulₗ_funSMulₗ (hJ : ∀ x, ∑ a, J a x ^ 2 = 1) (φ : SmoothForm I M ℝ k) :
    ∑ a, funSMulₗ (J a) (funSMulₗ (J a) φ) = φ := by
  apply Subtype.ext
  funext x
  simp only [Submodule.coe_sum, Finset.sum_apply, coe_funSMulₗ, smul_smul, ← Finset.sum_smul,
    ← sq, hJ, one_smul]

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- For a partition by squares, `∑ₐ Jₐ (dJₐ ∧ φ) = 0`: applying a differential `D` with the
Leibniz rule of `d` to `φ = ∑ₐ Jₐ (Jₐ φ)` gives `Dφ = 2 ∑ₐ Jₐ (dJₐ ∧ φ) + Dφ`. -/
private theorem sum_funSMulₗ_extDerivWedgeₗ
    (hD : ∀ k (g : C^∞⟮I, M; ℝ⟯) (φ : SmoothForm I M ℝ k),
      D k (funSMulₗ g φ) = extDerivWedgeₗ g k φ + funSMulₗ g (D k φ))
    (hJ : ∀ x, ∑ a, J a x ^ 2 = 1) (φ : SmoothForm I M ℝ k) :
    ∑ a, funSMulₗ (J a) (extDerivWedgeₗ (J a) k φ) = 0 := by
  have h := congrArg (D k) (sum_funSMulₗ_funSMulₗ hJ φ)
  rw [map_sum] at h
  simp only [hD, extDerivWedgeₗ_funSMulₗ, map_add, Finset.sum_add_distrib] at h
  rw [sum_funSMulₗ_funSMulₗ hJ] at h
  linear_combination (norm := module) (1 / 2 : ℝ) • h

/-- For a partition by squares, `∑ₐ Jₐ ι_(grad Jₐ) β = 0`: applying a codifferential `δ` with the
Leibniz rule of `d^*` to `β = ∑ₐ Jₐ (Jₐ β)` gives `δβ = δβ - 2 ∑ₐ Jₐ ι_(grad Jₐ) β`. -/
private theorem sum_funSMulₗ_gradInteriorₗ
    (hδ : ∀ {k l : ℕ} (hkl : k + 1 + l = m) (g : C^∞⟮I, M; ℝ⟯) (β : SmoothForm I M ℝ (k + 1)),
      δ hkl (funSMulₗ g β) = funSMulₗ g (δ hkl β) - gradInteriorₗ g k β)
    (hJ : ∀ x, ∑ a, J a x ^ 2 = 1) (hkl : k + 1 + l = m) (β : SmoothForm I M ℝ (k + 1)) :
    ∑ a, funSMulₗ (J a) (gradInteriorₗ (J a) k β) = 0 := by
  have h := congrArg (δ hkl) (sum_funSMulₗ_funSMulₗ hJ β)
  rw [map_sum] at h
  simp only [hδ, gradInteriorₗ_funSMulₗ, map_sub, Finset.sum_sub_distrib] at h
  rw [sum_funSMulₗ_funSMulₗ hJ] at h
  linear_combination (norm := module) (-1 / 2 : ℝ) • h

/-- The IMS identity in degree `0`, as an identity of smooth forms:
`∑ₐ Jₐ δD(Jₐ g) = δDg + ∑ₐ ι_(grad Jₐ)(dJₐ ∧ g)`. Each summand is
`h δD(h g) = δ(h (dh ∧ g)) + h² δDg - h ι_(grad h) Dg + ι_(grad h)(dh ∧ g)`. -/
private theorem sum_funSMulₗ_laplacian_funSMulₗ_zero
    (hD : ∀ k (g : C^∞⟮I, M; ℝ⟯) (φ : SmoothForm I M ℝ k),
      D k (funSMulₗ g φ) = extDerivWedgeₗ g k φ + funSMulₗ g (D k φ))
    (hδ : ∀ {k l : ℕ} (hkl : k + 1 + l = m) (g : C^∞⟮I, M; ℝ⟯) (β : SmoothForm I M ℝ (k + 1)),
      δ hkl (funSMulₗ g β) = funSMulₗ g (δ hkl β) - gradInteriorₗ g k β)
    (hJ : ∀ x, ∑ a, J a x ^ 2 = 1) (hkl : 0 + (l + 1) = m) (α : SmoothForm I M ℝ 0) :
    ∑ a, funSMulₗ (J a) (laplacian D δ hkl (funSMulₗ (J a) α)) =
      laplacian D δ hkl α + ∑ a, gradInteriorₗ (J a) 0 (extDerivWedgeₗ (J a) 0 α) := by
  have hl : 0 + 1 + l = m := by omega
  have key (h : C^∞⟮I, M; ℝ⟯) : funSMulₗ h (laplacian D δ hkl (funSMulₗ h α)) =
      δ hl (funSMulₗ h (extDerivWedgeₗ h 0 α)) + funSMulₗ h (funSMulₗ h (laplacian D δ hkl α)) -
        funSMulₗ h (gradInteriorₗ h 0 (D 0 α)) + gradInteriorₗ h 0 (extDerivWedgeₗ h 0 α) := by
    simp only [laplacian_zero_add_one D δ hkl hl, hD, hδ hl, map_add, map_sub]
    module
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← map_sum,
    sum_funSMulₗ_extDerivWedgeₗ hD hJ, sum_funSMulₗ_gradInteriorₗ hδ hJ hl,
    sum_funSMulₗ_funSMulₗ hJ, map_zero, zero_add, sub_zero]

/-- The IMS identity in the top degree, as an identity of smooth forms:
`∑ₐ Jₐ Dδ(Jₐ α) = Dδα + ∑ₐ dJₐ ∧ ι_(grad Jₐ) α`. Each summand is
`h Dδ(h α) = h² Dδα + h (dh ∧ δα) - D(h ι_(grad h) α) + dh ∧ ι_(grad h) α`. -/
private theorem sum_funSMulₗ_laplacian_funSMulₗ_top
    (hD : ∀ k (g : C^∞⟮I, M; ℝ⟯) (φ : SmoothForm I M ℝ k),
      D k (funSMulₗ g φ) = extDerivWedgeₗ g k φ + funSMulₗ g (D k φ))
    (hδ : ∀ {k l : ℕ} (hkl : k + 1 + l = m) (g : C^∞⟮I, M; ℝ⟯) (β : SmoothForm I M ℝ (k + 1)),
      δ hkl (funSMulₗ g β) = funSMulₗ g (δ hkl β) - gradInteriorₗ g k β)
    (hJ : ∀ x, ∑ a, J a x ^ 2 = 1) (hkl : k + 1 + 0 = m) (α : SmoothForm I M ℝ (k + 1)) :
    ∑ a, funSMulₗ (J a) (laplacian D δ hkl (funSMulₗ (J a) α)) =
      laplacian D δ hkl α + ∑ a, extDerivWedgeₗ (J a) k (gradInteriorₗ (J a) k α) := by
  have key (h : C^∞⟮I, M; ℝ⟯) : funSMulₗ h (laplacian D δ hkl (funSMulₗ h α)) =
      funSMulₗ h (funSMulₗ h (laplacian D δ hkl α)) + funSMulₗ h (extDerivWedgeₗ h k (δ hkl α)) -
        D k (funSMulₗ h (gradInteriorₗ h k α)) + extDerivWedgeₗ h k (gradInteriorₗ h k α) := by
    simp only [laplacian_add_one_zero, hD, hδ hkl, map_add, map_sub]
    module
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← map_sum,
    sum_funSMulₗ_extDerivWedgeₗ hD hJ, sum_funSMulₗ_gradInteriorₗ hδ hJ hkl,
    sum_funSMulₗ_funSMulₗ hJ, map_zero, add_zero, sub_zero]

/-- The IMS identity strictly between degree `0` and the top degree, as an identity of smooth
forms: `∑ₐ Jₐ Δ(Jₐ α) = Δα + ∑ₐ (dJₐ ∧ ι_(grad Jₐ) α + ι_(grad Jₐ)(dJₐ ∧ α))` for
`Δ = δD + Dδ`. Each summand is `h Δ(h α) = h² Δα + δ(h (dh ∧ α)) - D(h ι_(grad h) α)
- h ι_(grad h) Dα + h (dh ∧ δα) + (dh ∧ ι_(grad h) α + ι_(grad h)(dh ∧ α))`. -/
private theorem sum_funSMulₗ_laplacian_funSMulₗ_add_one_add_one
    (hD : ∀ k (g : C^∞⟮I, M; ℝ⟯) (φ : SmoothForm I M ℝ k),
      D k (funSMulₗ g φ) = extDerivWedgeₗ g k φ + funSMulₗ g (D k φ))
    (hδ : ∀ {k l : ℕ} (hkl : k + 1 + l = m) (g : C^∞⟮I, M; ℝ⟯) (β : SmoothForm I M ℝ (k + 1)),
      δ hkl (funSMulₗ g β) = funSMulₗ g (δ hkl β) - gradInteriorₗ g k β)
    (hJ : ∀ x, ∑ a, J a x ^ 2 = 1) (hkl : k + 1 + (l + 1) = m) (α : SmoothForm I M ℝ (k + 1)) :
    ∑ a, funSMulₗ (J a) (laplacian D δ hkl (funSMulₗ (J a) α)) =
      laplacian D δ hkl α + ∑ a, (extDerivWedgeₗ (J a) k (gradInteriorₗ (J a) k α) +
        gradInteriorₗ (J a) (k + 1) (extDerivWedgeₗ (J a) (k + 1) α)) := by
  have hkl' : k + 1 + 1 + l = m := by omega
  have key (h : C^∞⟮I, M; ℝ⟯) : funSMulₗ h (laplacian D δ hkl (funSMulₗ h α)) =
      funSMulₗ h (funSMulₗ h (laplacian D δ hkl α)) +
        δ hkl' (funSMulₗ h (extDerivWedgeₗ h (k + 1) α)) -
        D k (funSMulₗ h (gradInteriorₗ h k α)) -
        funSMulₗ h (gradInteriorₗ h (k + 1) (D (k + 1) α)) +
        funSMulₗ h (extDerivWedgeₗ h k (δ hkl α)) +
        (extDerivWedgeₗ h k (gradInteriorₗ h k α) +
          gradInteriorₗ h (k + 1) (extDerivWedgeₗ h (k + 1) α)) := by
    simp only [laplacian_add_one_add_one D δ hkl hkl', hD, hδ hkl, hδ hkl', map_add, map_sub]
    module
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← map_sum,
    sum_funSMulₗ_extDerivWedgeₗ hD hJ, sum_funSMulₗ_gradInteriorₗ hδ hJ hkl,
    sum_funSMulₗ_gradInteriorₗ hδ hJ hkl', sum_funSMulₗ_funSMulₗ hJ, map_zero, add_zero,
    sub_zero]

/-- **The IMS localization formula** for the Laplacian `δD + Dδ` of a pair `(D, δ)` satisfying the
Leibniz rules of the exterior derivative and the codifferential,
`D (g φ) = dg ∧ φ + g Dφ` and `δ (g β) = g δβ - ι_(grad g) β`: for smooth functions `Jₐ` with
`∑ₐ Jₐ² = 1`, at every point,

`∑ₐ Jₐ (δD + Dδ)(Jₐ α) = (δD + Dδ) α + (∑ₐ |grad Jₐ|²) α`.

This holds in every degree of a manifold of dimension `m`, where in degree `0` only `δD` and in the
top degree only `Dδ` is present. The pairs `(d, d^*)` and `(d_t, d_t^*)` satisfy these Leibniz
rules; see `TauCeti.sum_smul_wittenLaplacian_funSMulₗ_apply`. -/
theorem sum_smul_laplacian_funSMulₗ_apply
    (hD : ∀ k (g : C^∞⟮I, M; ℝ⟯) (φ : SmoothForm I M ℝ k),
      D k (funSMulₗ g φ) = extDerivWedgeₗ g k φ + funSMulₗ g (D k φ))
    (hδ : ∀ {k l : ℕ} (hkl : k + 1 + l = m) (g : C^∞⟮I, M; ℝ⟯) (β : SmoothForm I M ℝ (k + 1)),
      δ hkl (funSMulₗ g β) = funSMulₗ g (δ hkl β) - gradInteriorₗ g k β)
    (hJ : ∀ x, ∑ a, J a x ^ 2 = 1) (hm : Module.finrank ℝ E = m) (hkl : k + l = m)
    (α : SmoothForm I M ℝ k) (x : M) :
    ∑ a, J a x • (laplacian D δ hkl (funSMulₗ (J a) α)).val x =
      (laplacian D δ hkl α).val x + (∑ a, ‖Manifold.mgradient I (J a) x‖ ^ 2) • α.val x := by
  -- The left side is the value at `x` of `∑ₐ Jₐ Δ(Jₐ α)`, and the extra terms are `|grad Jₐ|² α`
  -- at `x` by the Koszul identity.
  have hval (φ : ι → SmoothForm I M ℝ k) :
      ∑ a, J a x • (φ a).val x = (∑ a, funSMulₗ (J a) (φ a)).val x := by
    simp only [Submodule.coe_sum, Finset.sum_apply, coe_funSMulₗ]
  rw [hval, Finset.sum_smul]
  rcases k with _ | k <;> rcases l with _ | l
  · -- On a zero-dimensional manifold the Laplacian and the gradients vanish.
    have : Subsingleton E := Module.finrank_zero_iff.1 (hm.trans (by omega))
    have h0 (a : ι) : ‖Manifold.mgradient I (J a) x‖ = 0 :=
      norm_eq_zero.2 (Subsingleton.elim (α := E) _ _)
    simp [h0]
  · simp only [sum_funSMulₗ_laplacian_funSMulₗ_zero hD hδ hJ hkl, Submodule.coe_add,
      Submodule.coe_sum, Pi.add_apply, Finset.sum_apply, gradInteriorₗ_extDerivWedgeₗ_zero_apply,
      real_inner_self_eq_norm_sq]
  · simp only [sum_funSMulₗ_laplacian_funSMulₗ_top hD hδ hJ hkl, Submodule.coe_add,
      Submodule.coe_sum, Pi.add_apply, Finset.sum_apply,
      extDerivWedgeₗ_gradInteriorₗ_apply_top (show Module.finrank ℝ E = k + 1 by omega),
      real_inner_self_eq_norm_sq]
  · simp only [sum_funSMulₗ_laplacian_funSMulₗ_add_one_add_one hD hδ hJ hkl, Submodule.coe_add,
      Submodule.coe_sum, Pi.add_apply, Finset.sum_apply, extDerivWedgeₗ_gradInteriorₗ_add_apply,
      real_inner_self_eq_norm_sq]

end SmoothForm

/-- **The IMS localization formula for the Witten Laplacian**: for smooth functions `Jₐ` on an
oriented Riemannian manifold, indexed by a finite type, with `∑ₐ Jₐ² = 1`, at every point,

`∑ₐ Jₐ Δ_t (Jₐ α) = Δ_t α + (∑ₐ |grad Jₐ|²) α`.

The potential `∑ₐ |grad Jₐ|²` does not depend on `t`. At `t = 0` this is the IMS formula for the
Hodge Laplacian (`TauCeti.wittenLaplacian_zero`). -/
theorem sum_smul_wittenLaplacian_funSMulₗ_apply (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hJ : ∀ x, ∑ a, J a x ^ 2 = 1) (hkl : k + l = m)
    (α : SmoothForm I M ℝ k) (x : M) :
    ∑ a, J a x • (wittenLaplacian o f t hkl (SmoothForm.funSMulₗ (J a) α)).val x =
      (wittenLaplacian o f t hkl α).val x +
        (∑ a, ‖Manifold.mgradient I (J a) x‖ ^ 2) • α.val x := by
  rw [wittenLaplacian_def]
  exact SmoothForm.sum_smul_laplacian_funSMulₗ_apply (fun _ g φ ↦ wittenExtDerivₗ_funSMulₗ f g t φ)
    (fun hkl g β ↦ wittenCodifferential_funSMulₗ o f g t hkl β) hJ
    (o.fact_finrank_tangentSpace x).out hkl α x

/-- **The integrated IMS localization formula for the Witten Laplacian**: for smooth functions
`Jₐ` on an oriented Riemannian manifold, indexed by a finite type, with `∑ₐ Jₐ² = 1`, and a
compactly supported smooth form `α`,

`∑ₐ ∫_M ⟨Δ_t (Jₐ α), Jₐ α⟩ vol = ∫_M ⟨Δ_t α, α⟩ vol + ∫_M (∑ₐ |grad Jₐ|²) |α|² vol`.

So the quadratic form of `Δ_t` splits along the partition of unity, up to the potential
`∑ₐ |grad Jₐ|²`, which does not depend on `t`. -/
theorem sum_integralTopForm_inner_wittenLaplacian_funSMulₗ (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hJ : ∀ x, ∑ a, J a x ^ 2 = 1) (hkl : k + l = m)
    {α : SmoothForm I M ℝ k} (hα : α ∈ compactlySupportedForms I M k) :
    ∑ a, integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((wittenLaplacian o f t hkl (SmoothForm.funSMulₗ (J a) α)).val x)
        ((SmoothForm.funSMulₗ (J a) α).val x) • riemannianVolumeForm o x) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) +
      integralTopForm o (fun x ↦ ((∑ a, ‖Manifold.mgradient I (J a) x‖ ^ 2) *
        alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x)) •
          riemannianVolumeForm o x) := by
  let b := Module.finBasisOfFinrankEq ℝ E (by simpa using o.card_eq.symm)
  -- Since `α` is compactly supported, the top forms `⟨α, β⟩ vol` are integrable.
  have hint (β : SmoothForm I M ℝ k) : IntegrableTopForm (fun x ↦
      alternatingFormInner (TangentSpace I x) k (α.val x) (β.val x) • riemannianVolumeForm o x) :=
    (SmoothForm.isSmoothForm_inner_smul_riemannianVolumeForm o hkl α β).integrableTopForm
      (RoughForm.isCompact_tsupport_inner_smul_riemannianVolumeForm o α.val β.val
        ((mem_compactlySupportedForms I).1 hα)) b
  -- Move `Jₐ` across the pairing: `⟨Δ_t (Jₐ α), Jₐ α⟩ = ⟨α, Jₐ Δ_t (Jₐ α)⟩`.
  have hmove (a : ι) : integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((wittenLaplacian o f t hkl (SmoothForm.funSMulₗ (J a) α)).val x)
        ((SmoothForm.funSMulₗ (J a) α).val x) • riemannianVolumeForm o x) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (α.val x)
        ((SmoothForm.funSMulₗ (J a)
          (wittenLaplacian o f t hkl (SmoothForm.funSMulₗ (J a) α))).val x) •
          riemannianVolumeForm o x) := by
    congr 1
    funext x
    simp only [SmoothForm.coe_funSMulₗ, map_smul, LinearMap.smul_apply,
      alternatingFormInner_comm (α.val x)]
  -- By the IMS formula, the moved forms sum to `⟨α, Δ_t α⟩ vol + (∑ₐ |grad Jₐ|²) |α|² vol`.
  have hsum : (∑ a, fun x ↦ alternatingFormInner (TangentSpace I x) k (α.val x)
        ((SmoothForm.funSMulₗ (J a)
          (wittenLaplacian o f t hkl (SmoothForm.funSMulₗ (J a) α))).val x) •
          riemannianVolumeForm o x) - (fun x ↦ alternatingFormInner (TangentSpace I x) k
        (α.val x) ((wittenLaplacian o f t hkl α).val x) • riemannianVolumeForm o x) =
      fun x ↦ ((∑ a, ‖Manifold.mgradient I (J a) x‖ ^ 2) *
        alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x)) •
          riemannianVolumeForm o x := by
    funext x
    rw [Pi.sub_apply, Finset.sum_apply]
    simp only [SmoothForm.coe_funSMulₗ]
    rw [← Finset.sum_smul, ← map_sum, sum_smul_wittenLaplacian_funSMulₗ_apply o f t hJ hkl α x,
      map_add, map_smul, smul_eq_mul, add_smul, add_sub_cancel_left]
  rw [Finset.sum_congr rfl fun a _ ↦ hmove a,
    ← integralTopForm_sum o _ _ fun a _ ↦ hint _, ← hsum,
    integralTopForm_sub_of_integrable o (IntegrableTopForm.sum b _ _ fun a _ ↦ hint _) (hint _),
    RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm o
      (wittenLaplacian o f t hkl α).val]
  ring

/-- **The IMS localization inequality for the Witten Laplacian**: if the potential of a partition
by squares is bounded, `∑ₐ |grad Jₐ|² ≤ C`, then on an oriented Riemannian manifold of positive
dimension, for every compactly supported smooth form `α`,

`∑ₐ ∫_M ⟨Δ_t (Jₐ α), Jₐ α⟩ vol ≤ ∫_M ⟨Δ_t α, α⟩ vol + C ∫_M |α|² vol`.

Lower bounds for the quadratic form of `Δ_t` on the localized pieces `Jₐ α` therefore give a lower
bound for that of `α`, at a cost `C` independent of `t`. -/
theorem sum_integralTopForm_inner_wittenLaplacian_funSMulₗ_le [NeZero m]
    (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ)
    (hJ : ∀ x, ∑ a, J a x ^ 2 = 1) {C : ℝ} (hC : ∀ x, ∑ a, ‖Manifold.mgradient I (J a) x‖ ^ 2 ≤ C)
    (hkl : k + l = m) {α : SmoothForm I M ℝ k} (hα : α ∈ compactlySupportedForms I M k) :
    ∑ a, integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((wittenLaplacian o f t hkl (SmoothForm.funSMulₗ (J a) α)).val x)
        ((SmoothForm.funSMulₗ (J a) α).val x) • riemannianVolumeForm o x) ≤
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) +
      C * integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        (α.val x) (α.val x) • riemannianVolumeForm o x) := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  let b := Module.finBasisOfFinrankEq ℝ E (by simpa using o.card_eq.symm)
  have hαα : Continuous fun x ↦ alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) :=
    (α.isSmoothForm.contMDiff_alternatingFormInner α.isSmoothForm).continuous
  -- The top forms `h |α|² vol` with `h` continuous are integrable, being supported in that of `α`.
  have hint {h : M → ℝ} (hh : Continuous h) : IntegrableTopForm (fun x ↦
      (h x * alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x)) •
        riemannianVolumeForm o x) := by
    refine (isSmoothForm_smul_riemannianVolumeForm o (f := fun x ↦
      h x * alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x))
      (hh.mul hαα)).integrableTopForm ?_ b
    have hc := RoughForm.isCompact_tsupport_inner_smul_riemannianVolumeForm o α.val
      (fun x ↦ h x • α.val x) ((mem_compactlySupportedForms I).1 hα)
    simpa only [map_smul, smul_eq_mul] using hc
  have hpot : Continuous fun x ↦ ∑ a, ‖Manifold.mgradient I (J a) x‖ ^ 2 :=
    continuous_finsetSum _ fun a _ ↦
      Manifold.continuous_norm_sq_mgradient ((J a).contMDiff.of_le (by simp))
  rw [sum_integralTopForm_inner_wittenLaplacian_funSMulₗ o f t hJ hkl hα,
    ← integralTopForm_mul_smul_riemannianVolumeForm, add_le_add_iff_left, ← sub_nonneg,
    ← integralTopForm_sub_of_integrable o (hint continuous_const) (hint hpot)]
  -- The integrand is `(C - ∑ₐ |grad Jₐ|²) |α|² vol`, with a nonnegative coefficient.
  have hsub : (fun x ↦ (C * alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x)) •
        riemannianVolumeForm o x) - (fun x ↦ ((∑ a, ‖Manifold.mgradient I (J a) x‖ ^ 2) *
        alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x)) • riemannianVolumeForm o x) =
      fun x ↦ ((C - ∑ a, ‖Manifold.mgradient I (J a) x‖ ^ 2) *
        alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x)) •
          riemannianVolumeForm o x := by
    funext x
    rw [Pi.sub_apply, sub_mul]
    exact (sub_smul _ _ _).symm
  rw [hsub]
  exact integralTopForm_smul_riemannianVolumeForm_nonneg o fun x ↦
    mul_nonneg (sub_nonneg.2 (hC x)) (alternatingFormInner_self_nonneg _)

end TauCeti
