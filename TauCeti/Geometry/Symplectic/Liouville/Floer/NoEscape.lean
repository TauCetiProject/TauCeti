/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import TauCeti.Geometry.Symplectic.Liouville.RadialHamiltonian
public import TauCeti.Geometry.Symplectic.Manifold.FloerMaximumPrinciple
import TauCeti.Analysis.Complex.HorizontalStrip
import TauCeti.Analysis.Complex.ReProdIm
import TauCeti.Geometry.Symplectic.JHolomorphic.Line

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
(`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_tendsto_cylinder_ends`). The same
holds for a cylinder read in the real coordinates `(s, t)`, a map `u : ℝ × ℝ → M` of period one in
`t` solving the Floer equation in the form used for compactness, `du - X_K dt` complex linear
(`liouvilleRadialCoordinate_le_of_isComplexLinearMap_perturbedMFDeriv`, in the same namespace).
This is the a priori bound which confines the Floer and continuation cylinders of Hamiltonians
linear at infinity to the compact set `{r ≤ R}`, the input needed before compactness for Floer
cylinders can be applied in the construction of symplectic homology.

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
* `liouvilleRadialCoordinate_le_of_isComplexLinearMap_perturbedMFDeriv`, in the namespace
  `TauCeti.IsLiouvilleCompletion`: the same for a Floer cylinder `ℝ × ℝ → M` in the real
  coordinates `(s, t)`.
* `TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_le_cylinder_ends_of_eq_comp`,
  `TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_tendsto_cylinder_ends_of_eq_comp`:
  the same two statements for Hamiltonians `φ ∘ r + b(w)` with an arbitrary `C²` profile `φ`.
* `TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_tendsto_halfCylinder_end`,
  `liouvilleRadialCoordinate_le_of_tendsto_halfCylinder_end_of_eq_comp` in the same namespace:
  the statements for half-cylinders with boundary circle in `{r ≤ R}`.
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
    (fun x _ v ↦ h.mextDeriv_hamiltonianVectorField _ x v) (fun w x hx v ↦ ?_) hends z
  rw [h.mextDeriv_eq]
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
  -- The open set `{r < R'}` is a neighbourhood of `{r ≤ R}`, to which the ends of `u` tend.
  have hU : {x | liouvilleRadialCoordinate Z W x < R'} ∈
      𝓝ˢ {x | liouvilleRadialCoordinate Z W x ≤ R} :=
    (isOpen_lt (h.continuous_liouvilleRadialCoordinate hZ) continuous_const).mem_nhdsSet.2
      fun _ hx ↦ lt_of_le_of_lt hx hR'
  obtain ⟨T, -, hT⟩ := ((atTop_basis (α := ℝ)).comap fun z : ℂ ↦ |z.re|).mem_iff.1
    (hper.tendsto_nhdsSet_of_tendsto_strip_ends hp hq hup huq hU)
  exact ⟨T, fun w hw ↦ (hT hw).le⟩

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

/-- **No escape for Floer cylinders in real coordinates.** Let `r` be the radial coordinate of a
completion of the Liouville domain `W`, let `R ≥ 1`, and let `K_z` be Hamiltonians with
`K_z = a(z) r + b(z)` on `{r > R}`, for a differentiable slope `a` which at every `t` is
nondecreasing in `s`. Let `J_z` be almost complex structures which on `{r > R}` are of contact type,
`dr ∘ J_z = -α`, and satisfy `ω(v, J_z v) ≥ 0`. Let `u : ℝ × ℝ → M` be a `C²` map of period one in
`t`, with `du - X_K dt` complex linear for `J_z(u)`, that is, `∂ₛu + J_z(u) (∂ₜu - X_{K_z}(u)) = 0`.
If, as `s → -∞` and `s → +∞`, the loops `t ↦ u (s, t)` converge, jointly in `s` and `t ∈ [0, 1]`, to
loops lying in `{r ≤ R}`, then `u` maps the whole cylinder into `{r ≤ R}`.

This is `TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_tendsto_cylinder_ends` for
maps of the real coordinates `(s, t)` instead of `s + i t`. -/
theorem liouvilleRadialCoordinate_le_of_isComplexLinearMap_perturbedMFDeriv
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val) {R : ℝ}
    (hR : 1 ≤ R) {K : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → SmoothAlmostComplexStructure I M}
    {a b : ℝ × ℝ → ℝ} {u : ℝ × ℝ → M} {p q : ℝ → M}
    (hK : ∀ z x, R < liouvilleRadialCoordinate Z W x →
      K z x = a z * liouvilleRadialCoordinate Z W x + b z)
    (ha : Differentiable ℝ a) (has : ∀ t, Monotone fun s ↦ a (s, t))
    (hJ : ∀ z x, R < liouvilleRadialCoordinate Z W x → ∀ v,
      mvfderiv I (liouvilleRadialCoordinate Z W) x (J z x v) = -α.val x ![v])
    (hJt : ∀ z x, R < liouvilleRadialCoordinate Z W x → ∀ v, 0 ≤ ω.eval₂ x v (J z x v))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((J z).almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) K u z).toLinearMap)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (p t) ≤ R)
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (q t) ≤ R)
    (hup : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto u (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 (p t)))
    (huq : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto u (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 (q t))) (z : ℝ × ℝ) :
    liouvilleRadialCoordinate Z W (u z) ≤ R := by
  -- Read the cylinder and its data in the complex coordinate `s + i t`.
  set c : ℂ →L[ℝ] ℝ × ℝ := ↑Complex.equivRealProdCLM with hc
  have hc1 : c 1 = stdComplexLineReal := by
    rw [hc, ContinuousLinearEquiv.coe_coe, equivRealProdCLM_one]
  have hcI : c Complex.I = stdComplexLineImag := by
    rw [hc, ContinuousLinearEquiv.coe_coe, equivRealProdCLM_I]
  have hcz (s : ℝ × ℝ) : c (s.1 + s.2 * Complex.I) = s := by ext <;> simp [hc]
  have hmf (w : ℂ) (v : ℂ) : mfderiv 𝓘(ℝ, ℂ) I (u ∘ c) w v =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u (c w) (c v) :=
    (mfderiv_comp_apply w ((hu (c w)).mdifferentiableAt (by norm_num)) c.mdifferentiableAt v).trans
      (congrArg _ (DFunLike.congr_fun (c.mfderiv_eq (x := w)) v))
  have hF (w : ℂ) : mfderiv 𝓘(ℝ, ℂ) I (u ∘ c) w (Complex.I : ℂ) =
      J (c w) (u (c w)) (mfderiv 𝓘(ℝ, ℂ) I (u ∘ c) w (1 : ℂ)) +
        ω.hamiltonianVectorField (K (c w)) (u (c w)) := by
    rw [hmf, hmf, hc1, hcI, ← sub_eq_iff_eq_add]
    simpa only [ContinuousLinearMap.coe_coe,
      SmoothTwoForm.perturbedMFDeriv_apply_stdComplexLineReal,
      SmoothTwoForm.perturbedMFDeriv_apply_stdComplexLineImag,
      SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
      SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero]
      using (isComplexLinearMap_stdComplexLine_iff _).1 (hfl (c w))
  have hbound := h.liouvilleRadialCoordinate_le_of_tendsto_cylinder_ends (u := u ∘ c)
    (J := J ∘ c) (K := K ∘ c) (a := a ∘ c) (b := b ∘ c) hZ hR (fun w ↦ hK (c w))
    (fun w ↦ hJ (c w)) (fun w ↦ hJt (c w)) (fun w ↦ ?_)
    ((h.continuous_liouvilleRadialCoordinate hZ).comp (hu.continuous.comp c.continuous))
    (fun w _ ↦ (hu.comp c.contMDiff) w) (fun w _ ↦ hF w)
    (fun w _ ↦ (ha _).comp w c.differentiableAt) (fun w _ ↦ ?_) hp hq
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) (z.1 + z.2 * Complex.I)
  · simpa only [Function.comp_apply, hcz] using hbound
  · simpa [hc] using hper w.re w.im
  · have hd : HasDerivAt (fun s ↦ a (s, w.im)) (fderiv ℝ (a ∘ c) w 1) w.re := by
      rw [hc, ContinuousLinearEquiv.coe_coe, fderiv_comp_equivRealProdCLM_one a w,
        stdComplexLineReal_eq, Complex.equivRealProdCLM_apply]
      exact (ha (w.re, w.im)).hasFDerivAt.comp_hasDerivAt w.re
        ((hasDerivAt_id w.re).prodMk (hasDerivAt_const w.re w.im))
    exact hd.deriv ▸ (has w.im).deriv_nonneg
  · simpa only [Function.comp_apply, hcz] using hup t ht
  · simpa only [Function.comp_apply, hcz] using huq t ht

/-! ### Half-cylinders -/

/-- A continuous retraction `c` of `ℂ` onto the half-plane `ℜ w ≤ σ`, `w ↦ min (ℜ w) σ + i ℑ w`. It
is the identity near each point with `ℜ w < σ`. -/
private theorem exists_retraction_re_le (σ : ℝ) :
    ∃ c : ℂ → ℂ, Continuous c ∧ (∀ w, c w = (min w.re σ : ℝ) + w.im * Complex.I) ∧
      (∀ w, (c w).re ≤ σ) ∧ (∀ w, w.re ≤ σ → c w = w) ∧ ∀ w : ℂ, w.re < σ → c =ᶠ[𝓝 w] id := by
  have hc (w : ℂ) (hw : w.re ≤ σ) : ((min w.re σ : ℝ) + w.im * Complex.I : ℂ) = w := by
    rw [min_eq_left hw, re_add_im]
  exact ⟨fun w ↦ (min w.re σ : ℝ) + w.im * Complex.I, by fun_prop, fun _ ↦ rfl, fun w ↦ by simp,
    hc, fun w hw ↦ Filter.mem_of_superset
      ((isOpen_lt continuous_re continuous_const).mem_nhds hw) fun y hy ↦ hc y (le_of_lt hy)⟩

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
  obtain ⟨c, hcc, hc, hcre, hcw, hcev⟩ := exists_retraction_re_le σ
  set v : ℂ → M := u ∘ c with hv
  have hvu (z : ℂ) (hz : z.re ≤ σ) : v z = u z := congrArg u (hcw z hz)
  have hvσ (z : ℂ) (hz : σ ≤ z.re) : v z = u (σ + z.im * Complex.I) := by
    rw [hv, Function.comp_apply, hc, min_eq_right hz]
  have hvc : Continuous v := hcont.comp_continuous hcc hcre
  refine ⟨v, hvc, fun z ↦ ?_, hvu, fun z hz ↦ ?_, fun t ht ↦ ?_, fun t _ ↦ ?_⟩
  · have hcI : c (z + Complex.I) = c z + Complex.I := by
      simp only [hc, add_re, I_re, add_zero, add_im, I_im, ofReal_add, ofReal_one]
      ring
    simpa only [hv, Function.comp_apply, hcI] using hper (c z) (hcre z)
  · have hlt : z.re < σ := by
      by_contra! hle
      exact hz.not_ge (hvσ z hle ▸ hσ _ (by simp))
    exact ⟨hlt, hvu z hlt.le ▸ hz, (hcev z hlt).fun_comp u⟩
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
  obtain ⟨c, -, -, hcre, hcw, hcev⟩ := exists_retraction_re_le σ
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
  obtain ⟨c, -, -, hcre, hcw, -⟩ := exists_retraction_re_le σ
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
