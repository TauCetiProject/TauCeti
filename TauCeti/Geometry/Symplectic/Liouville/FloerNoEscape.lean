/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Line
public import TauCeti.Geometry.Symplectic.Liouville.RadialHamiltonian
public import TauCeti.Geometry.Symplectic.Manifold.FloerMaximumPrinciple
import TauCeti.Analysis.Complex.HorizontalStrip
import TauCeti.Analysis.Complex.ReProdIm

/-!
# No escape for Floer cylinders of Hamiltonians linear or radial at infinity

Let `M` be a completion of the Liouville domain `W ⊆ M` for the symplectic form `ω = dα`, with
radial coordinate `r = TauCeti.liouvilleRadialCoordinate Z W` on its cylindrical end, and let
`R ≥ 1`. Symplectic homology is built from Floer cylinders `u : ℝ × (ℝ ⧸ ℤ) → M` of
Hamiltonians which are linear at infinity, `K = a r + b` on `{r > R}`, and from the continuation
cylinders between them, along which the slope `a` varies with the point `w = s + i t` of the
cylinder. Here a cylinder is a map `u : ℂ → M` periodic of period `I`, and it solves the Floer
equation

`∂ₜu = J_w(u) ∂ₛu + X_{K_w}(u)`,

with the convention `ι_{X_K} ω = dK`, at the points which it maps into `{r > R}`. If the almost
complex structures `J_w` are of contact type and tamed by `ω` on `{r > R}`, and the slope does
not decrease in `s`, then a Floer cylinder whose two ends lie in `{r ≤ R}` lies entirely in
`{r ≤ R}` (`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_le_cylinder_ends`), and
so does a Floer cylinder whose ends converge to loops in `{r ≤ R}`, such as `1`-periodic orbits
of the Hamiltonians at its ends
(`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_tendsto_cylinder_ends`). This is
the a priori bound which confines the Floer and continuation cylinders of Hamiltonians linear at
infinity to the compact set `{r ≤ R}`, the input needed before compactness for Floer cylinders can
be applied in the construction of symplectic homology.

On `{r > R}` the Hamiltonian vector field of `K_w` is `a(w) X_r`
(`TauCeti.IsLiouvilleCompletion.hamiltonianVectorField_eq_smul_of_eventuallyEq`), with
`α(X_r) = -r`
(`TauCeti.IsLiouvilleCompletion.apply_hamiltonianVectorField_liouvilleRadialCoordinate`) and
`ι_{X_r} dα = ι_{X_r} ω = dr`. So the bound is the maximum principle
`TauCeti.Pseudoholomorphic.comp_le_of_mfderiv_eq_add_smul_of_comp_le_cylinder_ends`, by which
`Δ(r ∘ u) = ω(∂ₛu, J ∂ₛu) + ∂ₛa r(u) ≥ 0` there.

The monotonicity of the slope is where the direction of continuation maps enters: where the
slope decreases in `s`, the term `∂ₛa r(u)` is negative and `r ∘ u` need not be subharmonic, so
continuation cylinders are only confined to a compact set when they go from a smaller slope to a
larger one.

The Hamiltonian need not be linear in `r`. If `K_w = φ ∘ r + b(w)` on `{r > R}` for a single `C²`
profile `φ`, for instance one that bends from a small slope near `∂W` to a steeper one, a Floer
cylinder whose ends lie in `{r ≤ R}` lies in `{r ≤ R}`
(`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_le_cylinder_ends_of_eq_comp`), and
so does one whose ends converge to loops in `{r ≤ R}`
(`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_tendsto_cylinder_ends_of_eq_comp`).
Here the slope along the cylinder is `φ'(r ∘ u)`, whose variation `φ''(r ∘ u) ∂ₛ(r ∘ u)` has no
sign, so `r ∘ u` is not subharmonic. It is a subsolution of `Δ + V·∇` for the drift
`V = -φ''(r ∘ u) r(u)` in the direction of `s`, to which the weak maximum principle still applies
(in the namespace `TauCeti.Pseudoholomorphic`,
`comp_le_of_mfderiv_eq_add_smul_of_mul_fderiv_le_of_comp_le_cylinder_ends`).
With `R = 1` such cylinders lie in `W` itself, whatever `φ` does outside `W`.

The same bounds hold for half-cylinders `u : (-∞, σ] × (ℝ ⧸ ℤ) → M` whose boundary circle lies in
`{r ≤ R}`, for instance in a compact Lagrangian of `W`, and whose loops converge as `s → -∞` to a
loop in `{r ≤ R}`
(`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_tendsto_halfCylinder_end`).
Extended by its boundary circle for `s ≥ σ`, such a half-cylinder is a continuous cylinder which
solves the Floer equation at every point where it lies in `{r > R}`. For the zero section of a
cotangent bundle these are the half-cylinders which define the Viterbo map from the symplectic
homology of `T*Q` to the homology of the free loop space of `Q`.

## Main results

* `TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_le_cylinder_ends`: a Floer
  cylinder of Hamiltonians linear at infinity, with slope nondecreasing in `s`, whose ends lie in
  `{r ≤ R}`, lies in `{r ≤ R}`.
* `TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_tendsto_cylinder_ends`: the same
  for a Floer cylinder whose ends converge to loops in `{r ≤ R}`.
* `TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_le_cylinder_ends_of_eq_comp`,
  `TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_tendsto_cylinder_ends_of_eq_comp`:
  the same two statements for Hamiltonians `φ ∘ r + b(w)` with an arbitrary `C²` profile `φ`.
* `TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_tendsto_halfCylinder_end`,
  `liouvilleRadialCoordinate_le_of_tendsto_halfCylinder_end_of_eq_comp` in the same namespace:
  the statements for half-cylinders with boundary circle in `{r ≤ R}`.
* `TauCeti.mfderiv_comp_equivRealProdCLM_I_eq`: a solution `u : ℝ × ℝ → M` of the Floer equation
  `∂_s u + J (∂_t u - X) = 0` solves `∂ₜu = J ∂ₛu + X` in the complex coordinate, the form of the
  equation used here.
* `TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_hamiltonianVectorField_eq_smul`:
  the common core, for any Hamiltonians whose vector fields on `{r > R}` along the cylinder are
  multiples `c(w) X_r` with `k ∂ₛ(r ∘ u) ≤ ∂ₛc` for a `k` bounded on bands.

## References

* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3 (the maximum principle for Floer cylinders of Hamiltonians linear at infinity).
* M. Abouzaid, *Symplectic cohomology and Viterbo's theorem*, in *Free loop spaces in geometry and
  topology*, IRMA Lect. Math. Theor. Phys. 24, 2015 (half-cylinders with boundary on the zero
  section of a cotangent bundle).
-/

public section

open Set Complex Filter
open scoped Manifold Topology

namespace TauCeti

section FloerEquation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]

/-- **The Floer equation in the complex coordinate.** If `u : ℝ × ℝ → M` solves the Floer equation
`∂_s u + J (∂_t u - X) = 0` at `(ℜ w, ℑ w)`, for an almost complex structure `J` and a vector field
`X`, then `u ∘ (ℜ, ℑ)` solves `∂_t u = J ∂_s u + X` at `w`, the form of the Floer equation in the
no-escape theorems below. Derivatives are those of Mathlib's `mfderiv`, zero where `u` is not
differentiable. -/
theorem mfderiv_comp_equivRealProdCLM_I_eq {J : SmoothAlmostComplexStructure I M}
    {u : ℝ × ℝ → M} {w : ℂ} {X : (y : M) → TangentSpace I y}
    (hfloer : mfderiv 𝓘(ℝ, ℝ × ℝ) I u (Complex.equivRealProdCLM w) stdComplexLineReal +
      J (u (Complex.equivRealProdCLM w))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (Complex.equivRealProdCLM w) stdComplexLineImag -
          X (u (Complex.equivRealProdCLM w))) = 0) :
    mfderiv 𝓘(ℝ, ℂ) I (u ∘ Complex.equivRealProdCLM) w (Complex.I : ℂ) =
      J ((u ∘ Complex.equivRealProdCLM) w)
          (mfderiv 𝓘(ℝ, ℂ) I (u ∘ Complex.equivRealProdCLM) w (1 : ℂ)) +
        X ((u ∘ Complex.equivRealProdCLM) w) := by
  -- The derivative of the composite applies the derivative of `u` to the image of the vector. If
  -- `u` is not differentiable, neither is the composite, and both derivatives vanish.
  have hd (v : ℂ) : mfderiv 𝓘(ℝ, ℂ) I (u ∘ Complex.equivRealProdCLM) w v =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u (Complex.equivRealProdCLM w) (Complex.equivRealProdCLM v) := by
    by_cases hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (Complex.equivRealProdCLM w)
    · exact congrArg (fun L ↦ L v) (hu.hasMFDerivAt.comp w
        (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).hasMFDerivAt).mfderiv
    · have hu' : ¬MDifferentiableAt 𝓘(ℝ, ℂ) I (u ∘ Complex.equivRealProdCLM) w := fun h ↦ by
        refine hu ?_
        rw [← Complex.equivRealProdCLM.symm_apply_apply w] at h
        simpa [Function.comp_def] using h.comp (Complex.equivRealProdCLM w)
          (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).mdifferentiableAt
      rw [mfderiv_zero_of_not_mdifferentiableAt hu, mfderiv_zero_of_not_mdifferentiableAt hu']
      rfl
  rw [hd, hd, equivRealProdCLM_one, equivRealProdCLM_I]
  set A := mfderiv 𝓘(ℝ, ℝ × ℝ) I u (Complex.equivRealProdCLM w) stdComplexLineReal
  -- Apply `J` to the equation and use `J² = -1`.
  have h' := congrArg (J.almostComplexStructureAt (u (Complex.equivRealProdCLM w))) hfloer
  simp only [← J.almostComplexStructureAt_apply] at h' ⊢
  rw [map_add, AlmostComplexStructure.apply_apply, map_zero, ← sub_eq_add_neg, sub_eq_zero] at h'
  exact sub_eq_iff_eq_add.1 h'.symm

end FloerEquation

namespace IsLiouvilleCompletion

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M} {Z : (x : M) → TangentSpace I x}
  {J : ℂ → SmoothAlmostComplexStructure I M} {u : ℂ → M} {K : ℂ → M → ℝ} {a b : ℂ → ℝ}

/-- **No escape for Floer cylinders whose Hamiltonian vector fields are radial.** Let `r` be the
radial coordinate of a completion of the Liouville domain `W`, let `R ≥ 1`, and let `J_w` be a
family of almost complex structures which on `{r > R}` are of contact type, `dr ∘ J_w = -α`, and
tamed by `ω`. Let `u : ℂ → M` be periodic of period `I`, a cylinder, with `r ∘ u` continuous, and
suppose that at the points `w` which it maps into `{r > R}`, `u` is `C²` and solves the Floer
equation `∂ₜu = J_w(u) ∂ₛu + X_{K_w}(u)`, where `X_{K_w}(u w) = c(w) X_r(u w)` for a slope `c`
differentiable at `w` whose variation in `s` is bounded below, `k(w) ∂ₛ(r ∘ u)(w) ≤ ∂ₛc(w)`, by a
function `k` bounded on each band `|ℜ w| ≤ S`. If `u` maps the two ends `|ℜ z| ≥ T` of the
cylinder into `{r ≤ R}`, then it maps the whole cylinder into `{r ≤ R}`.

This covers Hamiltonians `K_w = φ_w ∘ r + b(w)` whose profile depends on `w`, with
`c(w) = φ_w'(r(u w))` and `k(w) = φ_w''(r(u w))`, provided `∂ₛφ_w' ≥ 0` (continuation from smaller
to larger slopes) and `φ_w''` is bounded along `u` on each band. -/
theorem liouvilleRadialCoordinate_le_of_hamiltonianVectorField_eq_smul
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val) {R T : ℝ}
    (hR : 1 ≤ R) {c k : ℂ → ℝ}
    (hJ : ∀ w x, R < liouvilleRadialCoordinate Z W x → ∀ v,
      mvfderiv I (liouvilleRadialCoordinate Z W) x (J w x v) = -α.val x ![v])
    (htame : ∀ w x, R < liouvilleRadialCoordinate Z W x → ∀ v, 0 ≤ ω.eval₂ x v (J w x v))
    (hper : Function.Periodic u Complex.I) (hf : Continuous (liouvilleRadialCoordinate Z W ∘ u))
    (hu : ∀ z, R < liouvilleRadialCoordinate Z W (u z) → ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hF : ∀ z, R < liouvilleRadialCoordinate Z W (u z) →
      mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ) =
        J z (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)) + ω.hamiltonianVectorField (K z) (u z))
    (hX : ∀ z, R < liouvilleRadialCoordinate Z W (u z) → ω.hamiltonianVectorField (K z) (u z) =
      c z • ω.hamiltonianVectorField (liouvilleRadialCoordinate Z W) (u z))
    (hc : ∀ z, R < liouvilleRadialCoordinate Z W (u z) → DifferentiableAt ℝ c z)
    (hk : ∀ S : ℝ, ∃ β : ℝ, ∀ z : ℂ, |z.re| ≤ S → R < liouvilleRadialCoordinate Z W (u z) →
      |k z| ≤ β)
    (hcs : ∀ z, R < liouvilleRadialCoordinate Z W (u z) →
      k z * fderiv ℝ (liouvilleRadialCoordinate Z W ∘ u) z 1 ≤ fderiv ℝ c z 1)
    (hends : ∀ z : ℂ, T ≤ |z.re| → liouvilleRadialCoordinate Z W (u z) ≤ R) (z : ℂ) :
    liouvilleRadialCoordinate Z W (u z) ≤ R := by
  set r := liouvilleRadialCoordinate Z W
  have hW (x : M) (hx : R < r x) : x ∉ W := h.notMem_of_lt_liouvilleRadialCoordinate hZ hR hx
  refine Pseudoholomorphic.comp_le_of_mfderiv_eq_add_smul_of_mul_fderiv_le_of_comp_le_cylinder_ends
    (zero_le_one.trans hR) hper hf hu (fun w hw ↦ (hF w hw).trans (by rw [hX w hw])) hc hk hcs
    (fun x hx ↦ (h.contMDiffAt_liouvilleRadialCoordinate hZ (hW x hx)).of_le (by simp))
    (fun x _ ↦ ((isSmoothForm_def _ _).1 α.isSmoothForm x).of_le (by simp)) hJ
    (fun x hx ↦ h.apply_hamiltonianVectorField_liouvilleRadialCoordinate hZ (hW x hx))
    (fun x _ v ↦ ?_) (fun w x hx v ↦ ?_) hends z
  · -- `ι_{X_r} dα = ι_{X_r} ω = dr`.
    rw [h.mextDeriv_eq, ← SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_swap,
      h.isNondegenerate.eval₂_hamiltonianVectorField]
  · rw [h.mextDeriv_eq]
    simpa only [SmoothBundleForm.eval₂_apply] using htame w x hx v

/-- **No escape for Floer cylinders of Hamiltonians linear at infinity.** Let `r` be the radial
coordinate of a completion of the Liouville domain `W`, let `R ≥ 1`, and let `K_w` be a family of
Hamiltonians depending on the point `w` of the cylinder, linear at infinity in the sense that
`K_w = a(w) r + b(w)` on `{r > R}`. Let `J_w` be a family of almost complex structures which on
`{r > R}` are of contact type, `dr ∘ J_w = -α`, and tamed by `ω`.

Let `u : ℂ → M` be periodic of period `I`, a cylinder, with `r ∘ u` continuous. Suppose that at
the points `w` which it maps into `{r > R}`, `u` is `C²` and solves the Floer equation
`∂ₜu = J_w(u) ∂ₛu + X_{K_w}(u)`, and the slope `a` is differentiable at `w` and nondecreasing in
`s`, `∂ₛa(w) ≥ 0`. If `u` maps the two ends `|ℜ z| ≥ T` of the cylinder into `{r ≤ R}`, then it
maps the whole cylinder into `{r ≤ R}`. -/
theorem liouvilleRadialCoordinate_le_of_le_cylinder_ends (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) {R T : ℝ} (hR : 1 ≤ R)
    (hK : ∀ w x, R < liouvilleRadialCoordinate Z W x →
      K w x = a w * liouvilleRadialCoordinate Z W x + b w)
    (hJ : ∀ w x, R < liouvilleRadialCoordinate Z W x → ∀ v,
      mvfderiv I (liouvilleRadialCoordinate Z W) x (J w x v) = -α.val x ![v])
    (htame : ∀ w x, R < liouvilleRadialCoordinate Z W x → ∀ v, 0 ≤ ω.eval₂ x v (J w x v))
    (hper : Function.Periodic u Complex.I) (hf : Continuous (liouvilleRadialCoordinate Z W ∘ u))
    (hu : ∀ z, R < liouvilleRadialCoordinate Z W (u z) → ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hF : ∀ z, R < liouvilleRadialCoordinate Z W (u z) →
      mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ) =
        J z (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)) + ω.hamiltonianVectorField (K z) (u z))
    (ha : ∀ z, R < liouvilleRadialCoordinate Z W (u z) → DifferentiableAt ℝ a z)
    (has : ∀ z, R < liouvilleRadialCoordinate Z W (u z) → 0 ≤ fderiv ℝ a z 1)
    (hends : ∀ z : ℂ, T ≤ |z.re| → liouvilleRadialCoordinate Z W (u z) ≤ R) (z : ℂ) :
    liouvilleRadialCoordinate Z W (u z) ≤ R := by
  set r := liouvilleRadialCoordinate Z W
  -- On `{r > R}` the Hamiltonian vector field of `K_w` is `a(w) X_r`.
  have hX (w : ℂ) (hw : R < r (u w)) :
      ω.hamiltonianVectorField (K w) (u w) = a w • ω.hamiltonianVectorField r (u w) := by
    rw [h.hamiltonianVectorField_eq_smul_of_lt hZ hR (φ := fun ρ ↦ a w * ρ + b w) (hK w) hw
      (by fun_prop)]
    congr 1
    exact (((hasDerivAt_id _).const_mul (a w)).add_const (b w)).deriv.trans (mul_one _)
  exact liouvilleRadialCoordinate_le_of_hamiltonianVectorField_eq_smul (k := 0) h hZ hR hJ htame
    hper hf hu hF hX ha (fun _ ↦ ⟨0, fun _ _ _ ↦ by simp⟩) (fun w hw ↦ by simpa using has w hw)
    hends z

/-- If, as `s → -∞` and `s → +∞`, the loops `t ↦ u (s + i t)` of a cylinder converge, jointly in
`s` and `t ∈ [0, 1]`, to loops `p` and `q` lying in `{r ≤ R}`, then for every `R' > R` the two ends
`|ℜ w| ≥ T` of the cylinder lie in `{r ≤ R'}` for some `T`. -/
private theorem exists_le_cylinder_ends_of_tendsto (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) {R R' : ℝ} (hR' : R < R') {p q : ℝ → M}
    (hper : Function.Periodic u Complex.I)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (p t) ≤ R)
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (q t) ≤ R)
    (hup : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun s : ℝ × ℝ ↦ u (s.1 + s.2 * Complex.I))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 (p t)))
    (huq : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun s : ℝ × ℝ ↦ u (s.1 + s.2 * Complex.I))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 (q t))) :
    ∃ T : ℝ, ∀ w : ℂ, T ≤ |w.re| → liouvilleRadialCoordinate Z W (u w) ≤ R' := by
  -- On long enough ends the strip `ℝ × [0, 1]` lies in the open set `{r < R'}`.
  obtain ⟨T, hT⟩ := exists_forall_mem_of_tendsto_strip_ends
    (U := {x | liouvilleRadialCoordinate Z W x < R'})
    (isOpen_lt (h.continuous_liouvilleRadialCoordinate hZ) continuous_const)
    (fun t ht ↦ (hp t ht).trans_lt hR') (fun t ht ↦ (hq t ht).trans_lt hR') hup huq
  -- By periodicity the bound on the ends of the strip holds on the whole ends.
  refine ⟨T, fun w hw ↦ ?_⟩
  obtain ⟨w', hre, him, hw'⟩ := hper.exists_re_eq_and_im_mem_Ico_and_apply_eq w
  rw [← hw']
  exact (hT w' (hre ▸ hw) him.1 him.2.le).le

/-- **No escape for Floer cylinders whose ends converge to loops in `{r ≤ R}`.** Under the
hypotheses of `TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_le_cylinder_ends`,
suppose instead that as `s → -∞` and `s → +∞` the loops `t ↦ u (s + i t)` converge, jointly in
`s` and `t ∈ [0, 1]`, to loops `p` and `q` lying in `{r ≤ R}`, such as `1`-periodic orbits of the
Hamiltonians at the two ends. Then `u` maps the whole cylinder into `{r ≤ R}`. -/
theorem liouvilleRadialCoordinate_le_of_tendsto_cylinder_ends (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) {R : ℝ} (hR : 1 ≤ R) {p q : ℝ → M}
    (hK : ∀ w x, R < liouvilleRadialCoordinate Z W x →
      K w x = a w * liouvilleRadialCoordinate Z W x + b w)
    (hJ : ∀ w x, R < liouvilleRadialCoordinate Z W x → ∀ v,
      mvfderiv I (liouvilleRadialCoordinate Z W) x (J w x v) = -α.val x ![v])
    (htame : ∀ w x, R < liouvilleRadialCoordinate Z W x → ∀ v, 0 ≤ ω.eval₂ x v (J w x v))
    (hper : Function.Periodic u Complex.I) (hf : Continuous (liouvilleRadialCoordinate Z W ∘ u))
    (hu : ∀ z, R < liouvilleRadialCoordinate Z W (u z) → ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hF : ∀ z, R < liouvilleRadialCoordinate Z W (u z) →
      mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ) =
        J z (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)) + ω.hamiltonianVectorField (K z) (u z))
    (ha : ∀ z, R < liouvilleRadialCoordinate Z W (u z) → DifferentiableAt ℝ a z)
    (has : ∀ z, R < liouvilleRadialCoordinate Z W (u z) → 0 ≤ fderiv ℝ a z 1)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (p t) ≤ R)
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (q t) ≤ R)
    (hup : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun s : ℝ × ℝ ↦ u (s.1 + s.2 * Complex.I))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 (p t)))
    (huq : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun s : ℝ × ℝ ↦ u (s.1 + s.2 * Complex.I))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 (q t))) (z : ℂ) :
    liouvilleRadialCoordinate Z W (u z) ≤ R := by
  -- The ends only approach `{r ≤ R}`, so prove the bound `r ≤ R'` for every `R' > R`.
  refine le_of_forall_gt_imp_ge_of_dense fun R' hR' ↦ ?_
  obtain ⟨T, hends⟩ := exists_le_cylinder_ends_of_tendsto h hZ hR' hper hp hq hup huq
  have hgt (x : M) (hx : R' < liouvilleRadialCoordinate Z W x) :
      R < liouvilleRadialCoordinate Z W x := hR'.trans hx
  exact liouvilleRadialCoordinate_le_of_le_cylinder_ends h hZ (hR.trans hR'.le)
    (fun w x hx ↦ hK w x (hgt x hx)) (fun w x hx ↦ hJ w x (hgt x hx))
    (fun w x hx ↦ htame w x (hgt x hx)) hper hf (fun w hw ↦ hu w (hgt _ hw))
    (fun w hw ↦ hF w (hgt _ hw)) (fun w hw ↦ ha w (hgt _ hw)) (fun w hw ↦ has w (hgt _ hw))
    hends z

/-- **No escape for Floer cylinders of radial Hamiltonians.** Let `r` be the radial coordinate of
a completion of the Liouville domain `W`, let `R ≥ 1`, and let `K_w` be a family of Hamiltonians
which on `{r > R}` are, up to a constant depending on the point `w` of the cylinder, one `C²`
function of the radial coordinate: `K_w = φ ∘ r + b(w)`. Here `φ : ℝ → ℝ` is any `C²` function
(only its values on `(R, ∞)` enter `K`); it need not be linear, monotone, convex or concave.
Let `J_w` be a family of almost complex structures which on `{r > R}` are of contact type,
`dr ∘ J_w = -α`, and tamed by `ω`.

Let `u : ℂ → M` be periodic of period `I`, a cylinder, with `r ∘ u` continuous. Suppose that at
the points `w` which it maps into `{r > R}`, `u` is `C²` and solves the Floer equation
`∂ₜu = J_w(u) ∂ₛu + X_{K_w}(u)`. If `u` maps the two ends `|ℜ z| ≥ T` of the cylinder into
`{r ≤ R}`, then it maps the whole cylinder into `{r ≤ R}`. For `R = 1` the cylinder lies in `W`. -/
theorem liouvilleRadialCoordinate_le_of_le_cylinder_ends_of_eq_comp
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val) {R T : ℝ}
    (hR : 1 ≤ R) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hK : ∀ w x, R < liouvilleRadialCoordinate Z W x →
      K w x = φ (liouvilleRadialCoordinate Z W x) + b w)
    (hJ : ∀ w x, R < liouvilleRadialCoordinate Z W x → ∀ v,
      mvfderiv I (liouvilleRadialCoordinate Z W) x (J w x v) = -α.val x ![v])
    (htame : ∀ w x, R < liouvilleRadialCoordinate Z W x → ∀ v, 0 ≤ ω.eval₂ x v (J w x v))
    (hper : Function.Periodic u Complex.I) (hf : Continuous (liouvilleRadialCoordinate Z W ∘ u))
    (hu : ∀ z, R < liouvilleRadialCoordinate Z W (u z) → ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hF : ∀ z, R < liouvilleRadialCoordinate Z W (u z) →
      mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ) =
        J z (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)) + ω.hamiltonianVectorField (K z) (u z))
    (hends : ∀ z : ℂ, T ≤ |z.re| → liouvilleRadialCoordinate Z W (u z) ≤ R) (z : ℂ) :
    liouvilleRadialCoordinate Z W (u z) ≤ R := by
  set r := liouvilleRadialCoordinate Z W
  have hφ' : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
  -- On `{r > R}` the Hamiltonian vector field of `K_w` is `φ'(r) X_r`.
  have hX (w : ℂ) (hw : R < r (u w)) : ω.hamiltonianVectorField (K w) (u w) =
      (deriv φ ∘ r ∘ u) w • ω.hamiltonianVectorField r (u w) := by
    simpa only [Function.comp_apply, deriv_add_const] using
      h.hamiltonianVectorField_eq_smul_of_lt hZ hR (φ := fun ρ ↦ φ ρ + b w) (hK w) hw
        ((hφ.differentiable (by norm_num) _).add_const _)
  -- So the slope along `u` is `φ' ∘ r ∘ u`, whose variation in `s` is `φ''(r ∘ u) ∂ₛ(r ∘ u)`.
  have hc (w : ℂ) (hw : R < r (u w)) :
      HasFDerivAt (deriv φ ∘ r ∘ u) (deriv (deriv φ) (r (u w)) • fderiv ℝ (r ∘ u) w) w := by
    have hfd : DifferentiableAt ℝ (r ∘ u) w := (contMDiffAt_iff_contDiffAt.1
      (((h.contMDiffAt_liouvilleRadialCoordinate hZ
        (h.notMem_of_lt_liouvilleRadialCoordinate hZ hR hw)).of_le (by simp)).comp
          w (hu w hw))).differentiableAt (n := 2) two_ne_zero
    exact ((hφ'.differentiable one_ne_zero _).hasDerivAt).comp_hasFDerivAt w hfd.hasFDerivAt
  -- The drift coefficient `φ'' ∘ r ∘ u` is continuous and periodic, so bounded on every band.
  have hkper : Function.Periodic (deriv (deriv φ) ∘ r ∘ u) Complex.I := fun w ↦ by
    simp [hper w]
  refine liouvilleRadialCoordinate_le_of_hamiltonianVectorField_eq_smul
    (k := deriv (deriv φ) ∘ r ∘ u) h hZ hR hJ htame hper hf hu hF hX
    (fun w hw ↦ (hc w hw).differentiableAt) (fun S ↦ ?_)
    (fun w hw ↦ by rw [(hc w hw).fderiv]; simp [r]) hends z
  obtain ⟨β, hβ⟩ := hkper.exists_bound_of_continuousOn_reProdIm_univ isCompact_Icc
    ((hφ'.continuous_deriv le_rfl).comp hf).continuousOn
  exact ⟨β, fun w hw _ ↦ by simpa using hβ w ⟨abs_le.1 hw, mem_univ _⟩⟩

/-- **No escape for Floer cylinders of radial Hamiltonians whose ends converge to loops in
`{r ≤ R}`.** Under the hypotheses of
`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_le_cylinder_ends_of_eq_comp`,
suppose instead that as `s → -∞` and `s → +∞` the loops `t ↦ u (s + i t)` converge, jointly in
`s` and `t ∈ [0, 1]`, to loops `p` and `q` lying in `{r ≤ R}`, such as `1`-periodic orbits of the
Hamiltonian. Then `u` maps the whole cylinder into `{r ≤ R}`. -/
theorem liouvilleRadialCoordinate_le_of_tendsto_cylinder_ends_of_eq_comp
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val) {R : ℝ}
    (hR : 1 ≤ R) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {p q : ℝ → M}
    (hK : ∀ w x, R < liouvilleRadialCoordinate Z W x →
      K w x = φ (liouvilleRadialCoordinate Z W x) + b w)
    (hJ : ∀ w x, R < liouvilleRadialCoordinate Z W x → ∀ v,
      mvfderiv I (liouvilleRadialCoordinate Z W) x (J w x v) = -α.val x ![v])
    (htame : ∀ w x, R < liouvilleRadialCoordinate Z W x → ∀ v, 0 ≤ ω.eval₂ x v (J w x v))
    (hper : Function.Periodic u Complex.I) (hf : Continuous (liouvilleRadialCoordinate Z W ∘ u))
    (hu : ∀ z, R < liouvilleRadialCoordinate Z W (u z) → ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hF : ∀ z, R < liouvilleRadialCoordinate Z W (u z) →
      mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ) =
        J z (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)) + ω.hamiltonianVectorField (K z) (u z))
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (p t) ≤ R)
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (q t) ≤ R)
    (hup : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun s : ℝ × ℝ ↦ u (s.1 + s.2 * Complex.I))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 (p t)))
    (huq : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun s : ℝ × ℝ ↦ u (s.1 + s.2 * Complex.I))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 (q t))) (z : ℂ) :
    liouvilleRadialCoordinate Z W (u z) ≤ R := by
  -- The ends only approach `{r ≤ R}`, so prove the bound `r ≤ R'` for every `R' > R`.
  refine le_of_forall_gt_imp_ge_of_dense fun R' hR' ↦ ?_
  obtain ⟨T, hends⟩ := exists_le_cylinder_ends_of_tendsto h hZ hR' hper hp hq hup huq
  have hgt (x : M) (hx : R' < liouvilleRadialCoordinate Z W x) :
      R < liouvilleRadialCoordinate Z W x := hR'.trans hx
  exact liouvilleRadialCoordinate_le_of_le_cylinder_ends_of_eq_comp h hZ (hR.trans hR'.le) hφ
    (fun w x hx ↦ hK w x (hgt x hx)) (fun w x hx ↦ hJ w x (hgt x hx))
    (fun w x hx ↦ htame w x (hgt x hx)) hper hf (fun w hw ↦ hu w (hgt _ hw))
    (fun w hw ↦ hF w (hgt _ hw)) hends z

/-! ### Half-cylinders -/

omit [T2Space M] in
/-- A continuous half-cylinder `u` on `ℜ z ≤ σ`, whose boundary circle lies in `{r ≤ R}` and whose
loops converge to `p` as `s → -∞`, extends to a continuous cylinder `v`, constant in `s` on
`ℜ z ≥ σ`. The points which `v` maps into `{r > R}` lie over `ℜ z < σ`, where `v` agrees with `u`
nearby. -/
private theorem exists_cylinder_extension {r : M → ℝ} {R σ : ℝ} {p : ℝ → M}
    (hper : ∀ z : ℂ, z.re ≤ σ → u (z + Complex.I) = u z)
    (hcont : ContinuousOn u {z | z.re ≤ σ}) (hσ : ∀ z : ℂ, z.re = σ → r (u z) ≤ R)
    (hup : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun s : ℝ × ℝ ↦ u (s.1 + s.2 * Complex.I))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 (p t))) :
    ∃ v : ℂ → M, Continuous v ∧ Function.Periodic v Complex.I ∧ (∀ z, z.re ≤ σ → v z = u z) ∧
      (∀ z, R < r (v z) → z.re < σ ∧ R < r (u z) ∧ v =ᶠ[𝓝 z] u) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun s : ℝ × ℝ ↦ v (s.1 + s.2 * Complex.I))
        (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 (p t))) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun s : ℝ × ℝ ↦ v (s.1 + s.2 * Complex.I))
        (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 (u (σ + t * Complex.I))) := by
  set v : ℂ → M := fun z ↦ u ((min z.re σ : ℝ) + z.im * Complex.I) with hv
  have hvu (z : ℂ) (hz : z.re ≤ σ) : v z = u z := by simp only [hv, min_eq_left hz, re_add_im]
  have hvσ (z : ℂ) (hz : σ ≤ z.re) : v z = u (σ + z.im * Complex.I) := by
    simp only [hv, min_eq_right hz]
  have hvc : Continuous v := hcont.comp_continuous (by fun_prop) fun z ↦ by simp
  refine ⟨v, hvc, fun z ↦ ?_, hvu, fun z hz ↦ ?_, fun t ht ↦ ?_, fun t _ ↦ ?_⟩
  · refine Eq.trans ?_ (hper ((min z.re σ : ℝ) + z.im * Complex.I) (by simp))
    simp only [hv, add_re, I_re, add_zero, add_im, I_im, ofReal_add, ofReal_one]
    congr 1
    ring
  · have hlt : z.re < σ := by
      by_contra! hle
      exact hz.not_ge (hvσ z hle ▸ hσ _ (by simp))
    exact ⟨hlt, hvu z hlt.le ▸ hz, Filter.mem_of_superset
      ((isOpen_lt continuous_re continuous_const).mem_nhds hlt) fun y hy ↦ hvu y (le_of_lt hy)⟩
  · refine (hup t ht).congr' ?_
    filter_upwards [tendsto_fst.eventually (eventually_le_atBot σ)] with s hs
    exact (hvu _ (by simpa using hs)).symm
  · -- For `s ≥ σ` the loops of `v` are the boundary loop, which is continuous.
    have hc : Continuous fun τ : ℝ ↦ v (σ + τ * Complex.I) := hvc.comp (by fun_prop)
    have hlim := ((hc.tendsto t).mono_left nhdsWithin_le_nhds).comp
      (tendsto_snd (f := (atTop : Filter ℝ)) (g := 𝓝[Icc (0 : ℝ) 1] t))
    rw [hvu _ (by simp)] at hlim
    refine hlim.congr' ?_
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop σ)] with s hs
    simp only [Function.comp_apply]
    rw [hvσ _ (by simp), hvσ _ (by simpa using hs)]
    simp

/-- A retraction `c` of `ℂ` onto the half-plane `ℜ w ≤ σ`, such as `w ↦ min (ℜ w) σ + i ℑ w`. It is
the identity near each point with `ℜ w < σ`. -/
private theorem exists_retraction_re_le (σ : ℝ) :
    ∃ c : ℂ → ℂ, (∀ w, (c w).re ≤ σ) ∧ (∀ w, w.re ≤ σ → c w = w) ∧
      ∀ w : ℂ, w.re < σ → c =ᶠ[𝓝 w] id := by
  refine ⟨fun w ↦ (min w.re σ : ℝ) + w.im * Complex.I, fun w ↦ by simp, fun w hw ↦ ?_,
    fun w hw ↦ Filter.mem_of_superset ((isOpen_lt continuous_re continuous_const).mem_nhds hw)
      fun y hy ↦ ?_⟩
  · simp only [min_eq_left hw, re_add_im]
  · simp only [mem_ofPred_eq, id_eq]
    rw [min_eq_left (le_of_lt hy), re_add_im]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- The Floer equation at a point only depends on the map near that point. -/
private theorem floer_eq_congr_of_eventuallyEq {v : ℂ → M} {z : ℂ} (hv : v =ᶠ[𝓝 z] u)
    (hF : mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ) =
      J z (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)) + ω.hamiltonianVectorField (K z) (u z)) :
    mfderiv 𝓘(ℝ, ℂ) I v z (Complex.I : ℂ) =
      J z (v z) (mfderiv 𝓘(ℝ, ℂ) I v z (1 : ℂ)) + ω.hamiltonianVectorField (K z) (v z) := by
  -- The derivative of `u` is read at the equal point `v z`; both tangent spaces are `E`.
  have key (y : M) (hy : y = u z) : (mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ) : E) =
      (J z y (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ) : E) : E) + ω.hamiltonianVectorField (K z) y := by
    subst hy
    exact hF
  rw [hv.mfderiv_eq]
  exact key _ hv.eq_of_nhds

/-- **No escape for Floer half-cylinders of Hamiltonians linear at infinity.** Let `r` be the radial
coordinate of a completion of the Liouville domain `W`, let `R ≥ 1`, and for `ℜ w ≤ σ` let
`K_w = a(w) r + b(w)` on `{r > R}` and let `J_w` be almost complex structures which on `{r > R}` are
of contact type, `dr ∘ J_w = -α`, and tamed by `ω`.

Let `u` be a half-cylinder `(-∞, σ] × (ℝ ⧸ ℤ) → M`, a continuous map on `ℜ z ≤ σ` of period `I`.
Suppose that at the points `w` with `ℜ w < σ` which it maps into `{r > R}`, `u` is `C²` and solves
the Floer equation `∂ₜu = J_w(u) ∂ₛu + X_{K_w}(u)`, and the slope `a` is differentiable at `w` with
`∂ₛa(w) ≥ 0`. If `u` maps the boundary circle `ℜ z = σ` into `{r ≤ R}`, for instance into a compact
Lagrangian in `{r ≤ R}`, and as `s → -∞` the loops `t ↦ u (s + i t)` converge, jointly in `s` and
`t ∈ [0, 1]`, to a loop `p` in `{r ≤ R}`, then `u` maps the whole half-cylinder into `{r ≤ R}`. -/
theorem liouvilleRadialCoordinate_le_of_tendsto_halfCylinder_end (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) {R σ : ℝ} (hR : 1 ≤ R) {p : ℝ → M}
    (hK : ∀ w x, w.re ≤ σ → R < liouvilleRadialCoordinate Z W x →
      K w x = a w * liouvilleRadialCoordinate Z W x + b w)
    (hJ : ∀ w x, w.re ≤ σ → R < liouvilleRadialCoordinate Z W x → ∀ v,
      mvfderiv I (liouvilleRadialCoordinate Z W) x (J w x v) = -α.val x ![v])
    (htame : ∀ w x, w.re ≤ σ → R < liouvilleRadialCoordinate Z W x → ∀ v,
      0 ≤ ω.eval₂ x v (J w x v))
    (hper : ∀ z : ℂ, z.re ≤ σ → u (z + Complex.I) = u z)
    (hcont : ContinuousOn u {z | z.re ≤ σ})
    (hu : ∀ z : ℂ, z.re < σ → R < liouvilleRadialCoordinate Z W (u z) →
      ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hF : ∀ z : ℂ, z.re < σ → R < liouvilleRadialCoordinate Z W (u z) →
      mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ) =
        J z (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)) + ω.hamiltonianVectorField (K z) (u z))
    (ha : ∀ z : ℂ, z.re < σ → R < liouvilleRadialCoordinate Z W (u z) → DifferentiableAt ℝ a z)
    (has : ∀ z : ℂ, z.re < σ → R < liouvilleRadialCoordinate Z W (u z) → 0 ≤ fderiv ℝ a z 1)
    (hσ : ∀ z : ℂ, z.re = σ → liouvilleRadialCoordinate Z W (u z) ≤ R)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (p t) ≤ R)
    (hup : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun s : ℝ × ℝ ↦ u (s.1 + s.2 * Complex.I))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 (p t))) {z : ℂ} (hz : z.re ≤ σ) :
    liouvilleRadialCoordinate Z W (u z) ≤ R := by
  -- Extend `u` by its boundary circle to a cylinder, and `J`, `K`, `a`, `b` through a retraction
  -- onto the half-plane; then apply the statement for cylinders.
  obtain ⟨v, hvc, hvper, hvu, hv, hbot, htop⟩ := exists_cylinder_extension hper hcont hσ hup
  obtain ⟨c, hcre, hcw, hcev⟩ := exists_retraction_re_le σ
  rw [← hvu z hz]
  exact liouvilleRadialCoordinate_le_of_tendsto_cylinder_ends (J := J ∘ c) (K := K ∘ c)
    (a := a ∘ c) (b := b ∘ c) h hZ hR (fun w x hx ↦ hK (c w) x (hcre w) hx)
    (fun w x hx ↦ hJ (c w) x (hcre w) hx) (fun w x hx ↦ htame (c w) x (hcre w) hx) hvper
    ((h.continuous_liouvilleRadialCoordinate hZ).comp hvc)
    (fun w hw ↦ (hu w (hv w hw).1 (hv w hw).2.1).congr_of_eventuallyEq (hv w hw).2.2)
    (fun w hw ↦ by
      simpa only [Function.comp_apply, hcw w (hv w hw).1.le] using
        floer_eq_congr_of_eventuallyEq (hv w hw).2.2 (hF w (hv w hw).1 (hv w hw).2.1))
    (fun w hw ↦ (ha w (hv w hw).1 (hv w hw).2.1).congr_of_eventuallyEq
      ((hcev w (hv w hw).1).fun_comp a))
    (fun w hw ↦ by
      rw [((hcev w (hv w hw).1).fun_comp a).fderiv_eq]
      exact has w (hv w hw).1 (hv w hw).2.1) hp
    (fun t _ ↦ hσ _ (by simp)) hbot htop z

/-- **No escape for Floer half-cylinders of radial Hamiltonians.** Under the hypotheses of
`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_tendsto_halfCylinder_end`, suppose
instead that on `{r > R}` the Hamiltonians are `K_w = φ ∘ r + b(w)` for `ℜ w ≤ σ`, for one `C²`
function `φ : ℝ → ℝ`, which need not be linear, monotone, convex or concave. Then `u` maps the whole
half-cylinder into `{r ≤ R}`. -/
theorem liouvilleRadialCoordinate_le_of_tendsto_halfCylinder_end_of_eq_comp
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val) {R σ : ℝ}
    (hR : 1 ≤ R) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {p : ℝ → M}
    (hK : ∀ w x, w.re ≤ σ → R < liouvilleRadialCoordinate Z W x →
      K w x = φ (liouvilleRadialCoordinate Z W x) + b w)
    (hJ : ∀ w x, w.re ≤ σ → R < liouvilleRadialCoordinate Z W x → ∀ v,
      mvfderiv I (liouvilleRadialCoordinate Z W) x (J w x v) = -α.val x ![v])
    (htame : ∀ w x, w.re ≤ σ → R < liouvilleRadialCoordinate Z W x → ∀ v,
      0 ≤ ω.eval₂ x v (J w x v))
    (hper : ∀ z : ℂ, z.re ≤ σ → u (z + Complex.I) = u z)
    (hcont : ContinuousOn u {z | z.re ≤ σ})
    (hu : ∀ z : ℂ, z.re < σ → R < liouvilleRadialCoordinate Z W (u z) →
      ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hF : ∀ z : ℂ, z.re < σ → R < liouvilleRadialCoordinate Z W (u z) →
      mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ) =
        J z (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)) + ω.hamiltonianVectorField (K z) (u z))
    (hσ : ∀ z : ℂ, z.re = σ → liouvilleRadialCoordinate Z W (u z) ≤ R)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (p t) ≤ R)
    (hup : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun s : ℝ × ℝ ↦ u (s.1 + s.2 * Complex.I))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 (p t))) {z : ℂ} (hz : z.re ≤ σ) :
    liouvilleRadialCoordinate Z W (u z) ≤ R := by
  -- Extend `u` by its boundary circle to a cylinder, and `J`, `K`, `b` through a retraction onto
  -- the half-plane; then apply the statement for cylinders.
  obtain ⟨v, hvc, hvper, hvu, hv, hbot, htop⟩ := exists_cylinder_extension hper hcont hσ hup
  obtain ⟨c, hcre, hcw, -⟩ := exists_retraction_re_le σ
  rw [← hvu z hz]
  exact liouvilleRadialCoordinate_le_of_tendsto_cylinder_ends_of_eq_comp (J := J ∘ c)
    (K := K ∘ c) (b := b ∘ c) h hZ hR hφ (fun w x hx ↦ hK (c w) x (hcre w) hx)
    (fun w x hx ↦ hJ (c w) x (hcre w) hx) (fun w x hx ↦ htame (c w) x (hcre w) hx) hvper
    ((h.continuous_liouvilleRadialCoordinate hZ).comp hvc)
    (fun w hw ↦ (hu w (hv w hw).1 (hv w hw).2.1).congr_of_eventuallyEq (hv w hw).2.2)
    (fun w hw ↦ by
      simpa only [Function.comp_apply, hcw w (hv w hw).1.le] using
        floer_eq_congr_of_eventuallyEq (hv w hw).2.2 (hF w (hv w hw).1 (hv w hw).2.1)) hp
    (fun t _ ↦ hσ _ (by simp)) hbot htop z

end IsLiouvilleCompletion

end TauCeti
