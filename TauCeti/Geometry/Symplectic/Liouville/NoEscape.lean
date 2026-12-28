/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.CylindricalEnd
public import TauCeti.Geometry.Symplectic.Manifold.MaximumPrinciple
import TauCeti.Analysis.Complex.HorizontalStrip
import TauCeti.Geometry.Manifold.IntegralCurve.Interval

/-!
# No escape for `J`-holomorphic strips in a Liouville completion

Let `M` be a completion of the Liouville domain `W ⊆ M` for the symplectic form `ω = dα`, and let
`r = TauCeti.liouvilleRadialCoordinate Z W` be the radial coordinate of its cylindrical end
`M \ W`, smooth there by `TauCeti.IsLiouvilleCompletion.contMDiffAt_liouvilleRadialCoordinate`.
An almost complex structure `J` is of contact type on the part `{r > R}` of the end when
`dr ∘ J = -α` there.

This file proves that holomorphic strips cannot escape into the cylindrical end. Let `J_w` be a
family of almost complex structures depending on the point `w` of the strip, as for continuation
strips and parametrized families of strips. If every `J_w` is of contact type and tamed by `ω` on
`{r > R}`, for some `R ≥ 1`, then a strip `ℝ × [0, 1] → M` which solves `∂ₜu = J_w(u) ∂ₛu` where
it enters `{r > R}`, and whose two boundary lines and two ends `|ℜ z| ≥ T` lie in `{r ≤ R}`, lies
entirely in `{r ≤ R}`
(`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_le_strip_boundary_of_le_ends`).
This is the a priori bound on the images of Floer strips between exact Lagrangians contained in
`{r ≤ R}`, needed before compactness for holomorphic curves can be applied. It is the maximum
principle `TauCeti.Pseudoholomorphic.comp_le_of_comp_le_strip_boundary_of_comp_le_ends` for the
radial coordinate and the Liouville primitive, whose exterior derivative is `ω`.

The equation is only required at the points which `u` maps into `{r > R}`. So the bound applies to
Floer strips `∂ₜu = J_w(u) ∂ₛu + X_w(u)` whose Hamiltonian vector fields `X_w` vanish on
`{r > R}`, for instance continuation strips between Hamiltonians which are constant outside a
compact subset of `{r ≤ R}`, with the same `R` for every member of a family of such strips.

The boundary lines of a Floer strip need not stay in `{r ≤ R}`: they lie on two exact Lagrangians,
which are only required to be cylindrical at infinity. A set `L` is cylindrical on `{r > R}` when
every Liouville trajectory through a point of `L` in `{r > R}` stays in `L` as long as it stays in
`{r > R}`, so that `L ∩ {r > R}` is the cone over a subset of a level of `r`. The Liouville field
`Z` is then tangent to `L`, and if `L` is isotropic, in the sense that `ω` vanishes on pairs of
vectors of its tangent cones, the Liouville primitive vanishes on these tangent cones,
`α(v) = ω(Z, v) = 0` (`TauCeti.IsLiouvilleCompletion.apply_eq_zero_of_mem_mtangentConeAt`). Along
a boundary line mapped into such a Lagrangian the Cauchy--Riemann equation then gives the Neumann
condition `∂ₜ(r ∘ u) = -α(∂ₛu) = 0` of
`TauCeti.Pseudoholomorphic.comp_le_of_mapsTo_of_comp_le_strip_ends`. The ends of a Floer strip
converge to Hamiltonian chords, and if these chords lie in `{r ≤ R}`, then for every `R' > R` the
ends `|ℜ z| ≥ T` of the strip lie in `{r < R'}` once `T` is large
(`TauCeti.exists_forall_mem_of_tendsto_strip_ends`). So a strip between two exact Lagrangians
cylindrical on `{r > R}`, whose ends converge to chords in `{r ≤ R}`, lies in the compact set
`{r ≤ R}`
(`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_mapsTo_of_tendsto_strip_ends`).

For the end chords themselves, suppose that the two Lagrangians have no common point in
`{r > R}`, and that the Hamiltonians are constant on `{r > R}`, so that their Hamiltonian vector
fields vanish there. A chord entering `{r > R}` would then have zero velocity there, so it would
stay at a single point of `{r > R}` lying on both Lagrangians. Hence every chord lies in `{r ≤ R}`
(`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_hasMFDerivWithinAt`). For sets
cylindrical on `{r > R}` this disjointness only has to be checked on one level of `r`, where the
Lagrangians meet it in their Legendrian ends: the Liouville flow carries a common point in
`{r > R}` to a common point on any level above `R`
(`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_mem_of_mem`). So for a pair of
exact Lagrangians cylindrical on `{r > R}` with disjoint Legendrian ends, every strip whose ends
converge to chords of Hamiltonians constant on `{r > R}` lies in `{r ≤ R}`, with no hypothesis on
where its ends lie
(`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_mapsTo_of_tendsto_chord_ends`).
The bound depends only on the pair and on the region where the Hamiltonians and almost complex
structures vary, so it holds uniformly for the differential and continuation strips of the pair.

**Moving Lagrangian boundary.** Continuation strips between the Floer complexes of `(L₀, L₁)` and
of its image under compactly supported Hamiltonian isotopies have boundary conditions
`u(s) ∈ Λ₀ s` and `u(s + i) ∈ Λ₁ s` which move with the parameter `s`. If the moving sets agree
with fixed sets `L₀` and `L₁`, cylindrical and isotropic, on `{r > R}`, the same bound holds
(`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_mem_of_tendsto_strip_ends`,
`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_mem_of_tendsto_chord_ends`): the
boundary lines lie in the fixed sets `Lᵢ ∪ {r ≤ R}`, which are cylindrical and isotropic on
`{r > R}` since they agree there with `Lᵢ`. This covers the images `φ s (L)` of `L` under injective
maps fixing `{r > R}` pointwise, such as the time slices of a Hamiltonian isotopy whose
Hamiltonians are constant on `{r > R}`
(`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_mem_image_of_tendsto_chord_ends`):
an injective map fixing `{r > R}` pointwise maps no point of `{r ≤ R}` into `{r > R}`.

## Main results

* `TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_le_strip_boundary_of_le_ends`:
  a `J`-holomorphic strip with boundary lines and ends in `{r ≤ R}` lies in `{r ≤ R}`.
* `TauCeti.IsLiouvilleDomain.apply_eq_zero_of_eventually_flowOf_mem`: the Liouville primitive
  vanishes on the tangent cone of an isotropic set containing the Liouville trajectories through a
  point for small times.
* `TauCeti.IsLiouvilleCompletion.apply_eq_zero_of_mem_mtangentConeAt`: the Liouville primitive
  vanishes on the tangent cones of an isotropic set cylindrical on `{r > R}`.
* `TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_mapsTo_of_tendsto_strip_ends`:
  a `J`-holomorphic strip with boundary lines on isotropic sets cylindrical on `{r > R}`, and
  ends converging to chords in `{r ≤ R}`, lies in `{r ≤ R}`.
* `TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_mem_of_mem`: two sets cylindrical
  on `{r > R}` without common point on one level above `R` have no common point in `{r > R}`.
* `TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_hasMFDerivWithinAt`: chords,
  between two sets without common point in `{r > R}`, of vector fields vanishing on `{r > R}` lie
  in `{r ≤ R}`.
* `TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_mapsTo_of_tendsto_chord_ends`:
  a strip between two such Lagrangians, whose ends converge to such chords, lies in `{r ≤ R}`.
* `TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_mem_of_tendsto_strip_ends`,
  `TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_mem_of_tendsto_chord_ends`: the
  same bounds for strips whose boundary conditions move inside `{r ≤ R}` with the parameter `s`.
* `TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_mem_image_of_tendsto_chord_ends`:
  the bound for continuation strips with boundary on the images of the pair under injective maps
  fixing `{r > R}`, such as a compactly supported Hamiltonian isotopy.

## References

* M. Abouzaid and P. Seidel, *An open string analogue of Viterbo functoriality*, Geom. Topol.
  **14** (2010), 627--718; arXiv:0712.3177v2, Lemma 7.2.
* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3 (completions and almost complex structures of contact type).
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
  {J : ℂ → SmoothAlmostComplexStructure I M} {u : ℂ → M} {z : ℂ}

/-- **No escape for strips in a Liouville completion.** Let `r` be the radial coordinate of a
completion of the Liouville domain `W`, let `R ≥ 1`, and let `J_w` be a family of almost complex
structures depending on the point `w` of the strip. Suppose that on `{r > R}` every `J_w` is of
contact type, `dr ∘ J_w = -α`, and is tamed by `ω`, that is `ω(v, J_w v) ≥ 0`. Let `r ∘ u` be
continuous on the closed strip `ℝ × [0, 1]`, and let `u` be `C²` and solve
`∂ₜu = J_w(u) ∂ₛu` at the points `w` of the open strip `ℝ × (0, 1)` which it maps into
`{r > R}`. If `u` maps both boundary lines `ℑ z = 0` and `ℑ z = 1` into `{r ≤ R}`, and also the
two ends `|ℜ z| ≥ T` of the strip for some `T`, then `u` maps the whole strip into `{r ≤ R}`. -/
theorem liouvilleRadialCoordinate_le_of_le_strip_boundary_of_le_ends
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val) {R T : ℝ}
    (hR : 1 ≤ R)
    (hJ : ∀ w x, R < liouvilleRadialCoordinate Z W x → ∀ v,
      mvfderiv I (liouvilleRadialCoordinate Z W) x (J w x v) = -α.val x ![v])
    (htame : ∀ w x, R < liouvilleRadialCoordinate Z W x → ∀ v, 0 ≤ ω.eval₂ x v (J w x v))
    (hf : ContinuousOn (liouvilleRadialCoordinate Z W ∘ u) (univ ×ℂ Icc 0 1))
    (hu : ∀ z : ℂ, 0 < z.im → z.im < 1 → R < liouvilleRadialCoordinate Z W (u z) →
      ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hCR : ∀ z : ℂ, 0 < z.im → z.im < 1 → R < liouvilleRadialCoordinate Z W (u z) →
      mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ) = J z (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)))
    (h₀ : ∀ z : ℂ, z.im = 0 → liouvilleRadialCoordinate Z W (u z) ≤ R)
    (h₁ : ∀ z : ℂ, z.im = 1 → liouvilleRadialCoordinate Z W (u z) ≤ R)
    (hends : ∀ z : ℂ, T ≤ |z.re| → 0 ≤ z.im → z.im ≤ 1 → liouvilleRadialCoordinate Z W (u z) ≤ R)
    (hz₀ : 0 ≤ z.im) (hz₁ : z.im ≤ 1) : liouvilleRadialCoordinate Z W (u z) ≤ R := by
  -- On `{r > R}` the point lies outside `W`, where `r` is smooth.
  have hρ (x : M) (hx : R < liouvilleRadialCoordinate Z W x) :
      ContMDiffAt I 𝓘(ℝ) 2 (liouvilleRadialCoordinate Z W) x :=
    (h.contMDiffAt_liouvilleRadialCoordinate hZ
      (h.notMem_of_lt_liouvilleRadialCoordinate hZ hR hx)).of_le (by simp)
  refine Pseudoholomorphic.comp_le_of_comp_le_strip_boundary_of_comp_le_ends hf hu hCR hρ
    (fun x _ ↦ ((isSmoothForm_def _ _).1 α.isSmoothForm x).mdifferentiableAt (by simp)) hJ
    (fun w x hx v ↦ ?_) h₀ h₁ hends hz₀ hz₁
  rw [h.mextDeriv_eq]
  simpa only [SmoothBundleForm.eval₂_apply] using htame w x hx v

/-! ### Lagrangians cylindrical at infinity -/

end IsLiouvilleCompletion

namespace IsLiouvilleDomain

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M} {Z : (x : M) → TangentSpace I x}
  {L : Set M} {x : M} {v : TangentSpace I x}

/-- **The Liouville primitive vanishes on isotropic sets swept out by the Liouville flow.** Let
`L` be a set containing the Liouville trajectory through `x` for all small times, and suppose that
`ω` vanishes on pairs of vectors of the tangent cone of `L` at `x`, as it does on the tangent
spaces of a Lagrangian. Then the Liouville primitive `α` vanishes on that tangent cone: the
Liouville field `Z` is tangent to `L`, so `α(v) = ω(Z, v) = 0`. -/
theorem apply_eq_zero_of_eventually_flowOf_mem (h : IsLiouvilleDomain ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hL : ∀ᶠ t in 𝓝 0, flowOf Z t x ∈ L)
    (hiso : ∀ v ∈ mtangentConeAt I L x, ∀ w ∈ mtangentConeAt I L x, ω.eval₂ x v w = 0)
    (hv : v ∈ mtangentConeAt I L x) : α.val x ![v] = 0 := by
  -- The trajectory starts at `x`, so its velocity there is `Z x`.
  have hZx : Z x ∈ mtangentConeAt I L x := by
    have hZs : ContMDiff I I.tangent 1 (T% Z) := (h.contMDiff_of_interior_eq hZ).of_le (by simp)
    have hcone :=
      (isMIntegralCurveAt_flowOf hZs (mem_flowDomain_zero (hZs x))).mem_mtangentConeAt hL
    generalize hy : flowOf Z 0 x = y at hcone
    rw [flowOf_zero] at hy
    exact hy ▸ hcone
  rw [← hZ, RoughForm.interior_apply]
  simpa using hiso _ hZx _ hv

end IsLiouvilleDomain

namespace IsLiouvilleCompletion

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M} {Z : (x : M) → TangentSpace I x}
  {J : ℂ → SmoothAlmostComplexStructure I M} {u : ℂ → M} {z : ℂ}
  {L : Set M} {x : M} {v : TangentSpace I x}

/-- **The Liouville primitive vanishes on Lagrangians cylindrical at infinity.** Let `r` be the
radial coordinate of a completion of the Liouville domain `W`, and let `L` be cylindrical on the
region `{r > R}`: every Liouville trajectory through a point of `L` in `{r > R}` stays in `L` as
long as it stays in `{r > R}`, so that `L ∩ {r > R}` is the cone over a subset of a level of `r`.
If `ω` vanishes on pairs of vectors of the tangent cone of `L` at a point `x` with `r x > R`, then
the Liouville primitive `α` vanishes on that tangent cone. This is the condition `α|TL = 0` on the
cylindrical end of an exact Lagrangian. -/
theorem apply_eq_zero_of_mem_mtangentConeAt (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) {R : ℝ}
    (hL : ∀ t, R < liouvilleRadialCoordinate Z W (flowOf Z t x) → flowOf Z t x ∈ L)
    (hx : R < liouvilleRadialCoordinate Z W x)
    (hiso : ∀ v ∈ mtangentConeAt I L x, ∀ w ∈ mtangentConeAt I L x, ω.eval₂ x v w = 0)
    (hv : v ∈ mtangentConeAt I L x) : α.val x ![v] = 0 := by
  -- For small times the trajectory through `x` stays in `{r > R}`, hence in `L`.
  have hZs : ContMDiff I I.tangent 1 (T% Z) := (h.contMDiff_of_interior_eq hZ).of_le (by simp)
  have hcont : ContinuousAt (fun t ↦ liouvilleRadialCoordinate Z W (flowOf Z t x)) 0 :=
    (h.continuous_liouvilleRadialCoordinate hZ).continuousAt.comp
      (mdifferentiableAt_flowOf hZs (mem_flowDomain_zero (hZs x))).continuousAt
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), R < liouvilleRadialCoordinate Z W (flowOf Z t x) :=
    hcont.eventually (lt_mem_nhds (by simpa only [flowOf_zero] using hx))
  exact h.toIsLiouvilleDomain.apply_eq_zero_of_eventually_flowOf_mem hZ
    (hev.mono fun t ht ↦ hL t ht) hiso hv

/-- **No escape for strips between exact Lagrangians cylindrical at infinity.** Let `r` be the
radial coordinate of a completion of the Liouville domain `W`, let `R ≥ 1`, and let `J_w` be a
family of almost complex structures depending on the point `w` of the strip which, on `{r > R}`,
are of contact type, `dr ∘ J_w = -α`, and tamed by `ω`. Let `L₀` and `L₁` be cylindrical on
`{r > R}`, every Liouville trajectory through a point of `Lᵢ` in `{r > R}` staying in `Lᵢ` as long
as it stays in `{r > R}`, and isotropic there in the sense that `ω` vanishes on pairs of vectors of
their tangent cones, as for exact Lagrangians cylindrical at infinity.

Let `u` map the boundary line `ℑ z = 0` into `L₀` and the line `ℑ z = 1` into `L₁`, with `r ∘ u`
continuous on the closed strip `ℝ × [0, 1]`. Suppose that at the points of the open strip which it
maps into `{r > R}`, `u` is `C²` and solves `∂ₜu = J_w(u) ∂ₛu`, and that at the points of the
boundary lines which it maps into `{r > R}`, it has a derivative `Du z` within the closed strip
satisfying the Cauchy--Riemann equation `Du z I = J z (u z) (Du z 1)`. Finally suppose that as
`s → -∞` and `s → +∞` the maps `t ↦ u (s + i t)` converge, jointly in `s` and `t ∈ [0, 1]`, to
chords `p` and `q` lying in `{r ≤ R}`. Then `u` maps the whole strip into `{r ≤ R}`.

The equation is only required at the points which `u` maps into `{r > R}`, so this applies to Floer
strips whose Hamiltonian vector fields vanish there. -/
theorem liouvilleRadialCoordinate_le_of_mapsTo_of_tendsto_strip_ends
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val) {R : ℝ}
    (hR : 1 ≤ R) {L₀ L₁ : Set M} {p q : ℝ → M} {Du : (z : ℂ) → ℂ →L[ℝ] TangentSpace I (u z)}
    (hJ : ∀ w x, R < liouvilleRadialCoordinate Z W x → ∀ v,
      mvfderiv I (liouvilleRadialCoordinate Z W) x (J w x v) = -α.val x ![v])
    (htame : ∀ w x, R < liouvilleRadialCoordinate Z W x → ∀ v, 0 ≤ ω.eval₂ x v (J w x v))
    (hcyl₀ : ∀ x ∈ L₀, R < liouvilleRadialCoordinate Z W x → ∀ t,
      R < liouvilleRadialCoordinate Z W (flowOf Z t x) → flowOf Z t x ∈ L₀)
    (hcyl₁ : ∀ x ∈ L₁, R < liouvilleRadialCoordinate Z W x → ∀ t,
      R < liouvilleRadialCoordinate Z W (flowOf Z t x) → flowOf Z t x ∈ L₁)
    (hiso₀ : ∀ x ∈ L₀, R < liouvilleRadialCoordinate Z W x →
      ∀ v ∈ mtangentConeAt I L₀ x, ∀ w ∈ mtangentConeAt I L₀ x, ω.eval₂ x v w = 0)
    (hiso₁ : ∀ x ∈ L₁, R < liouvilleRadialCoordinate Z W x →
      ∀ v ∈ mtangentConeAt I L₁ x, ∀ w ∈ mtangentConeAt I L₁ x, ω.eval₂ x v w = 0)
    (hf : ContinuousOn (liouvilleRadialCoordinate Z W ∘ u) (univ ×ℂ Icc 0 1))
    (hu : ∀ z : ℂ, 0 < z.im → z.im < 1 → R < liouvilleRadialCoordinate Z W (u z) →
      ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hCR : ∀ z : ℂ, 0 < z.im → z.im < 1 → R < liouvilleRadialCoordinate Z W (u z) →
      mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ) = J z (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)))
    (hDu : ∀ z : ℂ, (z.im = 0 ∨ z.im = 1) → R < liouvilleRadialCoordinate Z W (u z) →
      HasMFDerivWithinAt 𝓘(ℝ, ℂ) I u (univ ×ℂ Icc 0 1) z (Du z))
    (hCRbdry : ∀ z : ℂ, (z.im = 0 ∨ z.im = 1) → R < liouvilleRadialCoordinate Z W (u z) →
      Du z (Complex.I : ℂ) = J z (u z) (Du z 1))
    (hL₀ : MapsTo u {z : ℂ | z.im = 0} L₀) (hL₁ : MapsTo u {z : ℂ | z.im = 1} L₁)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (p t) ≤ R)
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (q t) ≤ R)
    (hup : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun s : ℝ × ℝ ↦ u (s.1 + s.2 * Complex.I))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 (p t)))
    (huq : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun s : ℝ × ℝ ↦ u (s.1 + s.2 * Complex.I))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 (q t)))
    (hz₀ : 0 ≤ z.im) (hz₁ : z.im ≤ 1) : liouvilleRadialCoordinate Z W (u z) ≤ R := by
  -- The ends only approach `{r ≤ R}`, so prove the bound `r ≤ R'` for every `R' > R`: on long
  -- enough ends the strip lies in the open set `{r < R'}`.
  refine le_of_forall_gt_imp_ge_of_dense fun R' hR' ↦ ?_
  obtain ⟨T, hT⟩ := exists_forall_mem_of_tendsto_strip_ends
    (U := {x | liouvilleRadialCoordinate Z W x < R'})
    (isOpen_lt (h.continuous_liouvilleRadialCoordinate hZ) continuous_const)
    (fun t ht ↦ (hp t ht).trans_lt hR') (fun t ht ↦ (hq t ht).trans_lt hR') hup huq
  -- On `{r > R'}` the point lies outside `W`, where `r` is smooth.
  have hρ (x : M) (hx : R' < liouvilleRadialCoordinate Z W x) :
      ContMDiffAt I 𝓘(ℝ) 2 (liouvilleRadialCoordinate Z W) x :=
    (h.contMDiffAt_liouvilleRadialCoordinate hZ
      ((h.one_lt_liouvilleRadialCoordinate_iff hZ).1 ((hR.trans_lt hR').trans hx))).of_le
        (by simp)
  refine Pseudoholomorphic.comp_le_of_mapsTo_of_comp_le_strip_ends hf
    (fun z h₀ h₁ hRz ↦ hu z h₀ h₁ (hR'.trans hRz)) (fun z h₀ h₁ hRz ↦ hCR z h₀ h₁ (hR'.trans hRz))
    hρ (fun x _ ↦ ((isSmoothForm_def _ _).1 α.isSmoothForm x).mdifferentiableAt (by simp))
    (fun w x hx ↦ hJ w x (hR'.trans hx)) (fun w x hx v ↦ ?_)
    (fun z hz hRz ↦ hDu z hz (hR'.trans hRz)) (fun z hz hRz ↦ hCRbdry z hz (hR'.trans hRz)) hL₀ hL₁
    (fun x hx hRx v hv ↦ h.apply_eq_zero_of_mem_mtangentConeAt hZ (hcyl₀ x hx (hR'.trans hRx))
      (hR'.trans hRx) (hiso₀ x hx (hR'.trans hRx)) hv)
    (fun x hx hRx v hv ↦ h.apply_eq_zero_of_mem_mtangentConeAt hZ (hcyl₁ x hx (hR'.trans hRx))
      (hR'.trans hRx) (hiso₁ x hx (hR'.trans hRx)) hv)
    (fun z hz h₀ h₁ ↦ (hT z hz h₀ h₁).le) hz₀ hz₁
  rw [h.mextDeriv_eq]
  simpa only [SmoothBundleForm.eval₂_apply] using htame w x (hR'.trans hx) v

/-! ### Pairs with disjoint ends and their chords -/

/-- **Cylindrical sets with disjoint ends are disjoint on the cylindrical end.** Let `r` be the
radial coordinate of a completion of the Liouville domain `W`, let `1 ≤ R < R'`, and let `L₀` and
`L₁` be cylindrical on `{r > R}`: every Liouville trajectory through a point of `Lᵢ` in
`{r > R}` stays in `Lᵢ` as long as it stays in `{r > R}`. If `L₀` and `L₁` have no common point
on the level `{r = R'}`, then they have no common point in `{r > R}`. For exact Lagrangians
cylindrical at infinity this says that the pair is disjoint on the cylindrical end as soon as its
Legendrian ends, the intersections with one level of `r`, are disjoint: the Liouville flow
carries a common point in `{r > R}` to a common point on the level `{r = R'}`. -/
theorem liouvilleRadialCoordinate_le_of_mem_of_mem (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) {R R' : ℝ} (hR : 1 ≤ R) (hRR' : R < R')
    {L₀ L₁ : Set M}
    (hcyl₀ : ∀ x ∈ L₀, R < liouvilleRadialCoordinate Z W x → ∀ t,
      R < liouvilleRadialCoordinate Z W (flowOf Z t x) → flowOf Z t x ∈ L₀)
    (hcyl₁ : ∀ x ∈ L₁, R < liouvilleRadialCoordinate Z W x → ∀ t,
      R < liouvilleRadialCoordinate Z W (flowOf Z t x) → flowOf Z t x ∈ L₁)
    (hR' : ∀ x ∈ L₀, x ∈ L₁ → liouvilleRadialCoordinate Z W x ≠ R')
    (hx₀ : x ∈ L₀) (hx₁ : x ∈ L₁) : liouvilleRadialCoordinate Z W x ≤ R := by
  by_contra! hxR
  have hr := liouvilleRadialCoordinate_pos Z W x
  have hxW : x ∉ W := h.notMem_of_lt_liouvilleRadialCoordinate hZ hR hxR
  -- Flowing for the time `log R' - log r(x)` multiplies `r` by `R' / r(x)`.
  have hexp : Real.exp (Real.log R' - Real.log (liouvilleRadialCoordinate Z W x)) *
      liouvilleRadialCoordinate Z W x = R' := by
    rw [Real.exp_sub, Real.exp_log (by linarith), Real.exp_log hr, div_mul_cancel₀ _ hr.ne']
  have hflow : liouvilleRadialCoordinate Z W
      (flowOf Z (Real.log R' - Real.log (liouvilleRadialCoordinate Z W x)) x) = R' := by
    rw [h.liouvilleRadialCoordinate_flowOf_of_notMem hZ hxW
      (h.flowOf_notMem_of_one_lt_exp_mul hZ hxW (by linarith)), hexp]
  have hRt : R < liouvilleRadialCoordinate Z W
      (flowOf Z (Real.log R' - Real.log (liouvilleRadialCoordinate Z W x)) x) := by
    rw [hflow]
    exact hRR'
  exact hR' _ (hcyl₀ x hx₀ hxR _ hRt) (hcyl₁ x hx₁ hxR _ hRt) hflow

/-- **Chords of a pair disjoint at infinity stay in a compact region.** Let `r` be the radial
coordinate of a completion of the Liouville domain `W`, and let `L₀` and `L₁` have no common
point in `{r > R}`. Let `X_t` be time-dependent vector fields vanishing on `{r > R}`, such as the
Hamiltonian vector fields of Hamiltonians which are constant there
(`TauCeti.SmoothTwoForm.hamiltonianVectorField_eq_zero_of_eventuallyEq`). Then a chord `γ` from
`L₀` to `L₁`, with `γ'(t) = X_t(γ(t))` for `t ∈ [0, 1]`, velocities taken within `[0, 1]`, lies
in `{r ≤ R}`: on entering `{r > R}` it would stop, so it would stay at one point of `{r > R}`
common to `L₀` and `L₁` (`IsOpen.apply_notMem_of_hasMFDerivWithinAt_of_eq_zero`). -/
theorem liouvilleRadialCoordinate_le_of_hasMFDerivWithinAt (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) {R : ℝ} {L₀ L₁ : Set M}
    {X : ℝ → (x : M) → TangentSpace I x} {γ : ℝ → M}
    (hL : ∀ x ∈ L₀, x ∈ L₁ → liouvilleRadialCoordinate Z W x ≤ R)
    (hX : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, R < liouvilleRadialCoordinate Z W x → X t x = 0)
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I γ (Icc 0 1) t ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t))))
    (h₀ : γ 0 ∈ L₀) (h₁ : γ 1 ∈ L₁) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    liouvilleRadialCoordinate Z W (γ t) ≤ R :=
  not_lt.1 <| IsOpen.apply_notMem_of_hasMFDerivWithinAt_of_eq_zero
    (U := {x | R < liouvilleRadialCoordinate Z W x})
    (isOpen_lt continuous_const (h.continuous_liouvilleRadialCoordinate hZ))
    (fun x hx₀ hx₁ ↦ (hL x hx₀ hx₁).not_gt) hX hγ h₀ h₁ ht

/-- **No escape for Floer strips between exact Lagrangians disjoint at infinity.** Let `r` be
the radial coordinate of a completion of the Liouville domain `W`, let `R ≥ 1`, and let `J_w` be a
family of almost complex structures depending on the point `w` of the strip which, on `{r > R}`,
are of contact type, `dr ∘ J_w = -α`, and tamed by `ω`. Let `L₀` and `L₁` be cylindrical and
isotropic on `{r > R}`, as in
`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_mapsTo_of_tendsto_strip_ends`, and
without common point in `{r > R}`; by
`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_mem_of_mem` it suffices that their
ends are disjoint on one level of `r`.

Let `u` map the boundary line `ℑ z = 0` into `L₀` and the line `ℑ z = 1` into `L₁`, satisfy the
Cauchy--Riemann equation `∂ₜu = J_w(u) ∂ₛu` at the points of the closed strip which it maps into
`{r > R}`, and converge as `s → -∞` and `s → +∞` to paths `p` and `q`. If `p` and `q` are chords
from `L₀` to `L₁` of time-dependent vector fields `X_t` and `Y_t` vanishing on `{r > R}`, for
instance of the Hamiltonians at the two ends of a Floer or continuation strip, constant on
`{r > R}`, then `u` maps the whole strip into the compact set `{r ≤ R}`. The bound `R` depends
only on the pair and on the region where the data vary, so it is uniform over every family of
such strips. -/
theorem liouvilleRadialCoordinate_le_of_mapsTo_of_tendsto_chord_ends
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val) {R : ℝ}
    (hR : 1 ≤ R) {L₀ L₁ : Set M} {p q : ℝ → M} {X Y : ℝ → (x : M) → TangentSpace I x}
    {Du : (z : ℂ) → ℂ →L[ℝ] TangentSpace I (u z)}
    (hJ : ∀ w x, R < liouvilleRadialCoordinate Z W x → ∀ v,
      mvfderiv I (liouvilleRadialCoordinate Z W) x (J w x v) = -α.val x ![v])
    (htame : ∀ w x, R < liouvilleRadialCoordinate Z W x → ∀ v, 0 ≤ ω.eval₂ x v (J w x v))
    (hcyl₀ : ∀ x ∈ L₀, R < liouvilleRadialCoordinate Z W x → ∀ t,
      R < liouvilleRadialCoordinate Z W (flowOf Z t x) → flowOf Z t x ∈ L₀)
    (hcyl₁ : ∀ x ∈ L₁, R < liouvilleRadialCoordinate Z W x → ∀ t,
      R < liouvilleRadialCoordinate Z W (flowOf Z t x) → flowOf Z t x ∈ L₁)
    (hiso₀ : ∀ x ∈ L₀, R < liouvilleRadialCoordinate Z W x →
      ∀ v ∈ mtangentConeAt I L₀ x, ∀ w ∈ mtangentConeAt I L₀ x, ω.eval₂ x v w = 0)
    (hiso₁ : ∀ x ∈ L₁, R < liouvilleRadialCoordinate Z W x →
      ∀ v ∈ mtangentConeAt I L₁ x, ∀ w ∈ mtangentConeAt I L₁ x, ω.eval₂ x v w = 0)
    (hL : ∀ x ∈ L₀, x ∈ L₁ → liouvilleRadialCoordinate Z W x ≤ R)
    (hf : ContinuousOn (liouvilleRadialCoordinate Z W ∘ u) (univ ×ℂ Icc 0 1))
    (hu : ∀ z : ℂ, 0 < z.im → z.im < 1 → R < liouvilleRadialCoordinate Z W (u z) →
      ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hCR : ∀ z : ℂ, 0 < z.im → z.im < 1 → R < liouvilleRadialCoordinate Z W (u z) →
      mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ) = J z (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)))
    (hDu : ∀ z : ℂ, (z.im = 0 ∨ z.im = 1) → R < liouvilleRadialCoordinate Z W (u z) →
      HasMFDerivWithinAt 𝓘(ℝ, ℂ) I u (univ ×ℂ Icc 0 1) z (Du z))
    (hCRbdry : ∀ z : ℂ, (z.im = 0 ∨ z.im = 1) → R < liouvilleRadialCoordinate Z W (u z) →
      Du z (Complex.I : ℂ) = J z (u z) (Du z 1))
    (hL₀ : MapsTo u {z : ℂ | z.im = 0} L₀) (hL₁ : MapsTo u {z : ℂ | z.im = 1} L₁)
    (hX : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, R < liouvilleRadialCoordinate Z W x → X t x = 0)
    (hY : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, R < liouvilleRadialCoordinate Z W x → Y t x = 0)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I p (Icc 0 1) t ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (p t))))
    (hq : ∀ t ∈ Icc (0 : ℝ) 1,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I q (Icc 0 1) t ((1 : ℝ →L[ℝ] ℝ).smulRight (Y t (q t))))
    (hp₀ : p 0 ∈ L₀) (hp₁ : p 1 ∈ L₁) (hq₀ : q 0 ∈ L₀) (hq₁ : q 1 ∈ L₁)
    (hup : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun s : ℝ × ℝ ↦ u (s.1 + s.2 * Complex.I))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 (p t)))
    (huq : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun s : ℝ × ℝ ↦ u (s.1 + s.2 * Complex.I))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 (q t)))
    (hz₀ : 0 ≤ z.im) (hz₁ : z.im ≤ 1) : liouvilleRadialCoordinate Z W (u z) ≤ R :=
  h.liouvilleRadialCoordinate_le_of_mapsTo_of_tendsto_strip_ends hZ hR hJ htame hcyl₀ hcyl₁
    hiso₀ hiso₁ hf hu hCR hDu hCRbdry hL₀ hL₁
    (fun _ ht ↦ h.liouvilleRadialCoordinate_le_of_hasMFDerivWithinAt hZ hL hX hp hp₀ hp₁ ht)
    (fun _ ht ↦ h.liouvilleRadialCoordinate_le_of_hasMFDerivWithinAt hZ hL hY hq hq₀ hq₁ ht)
    hup huq hz₀ hz₁

/-! ### Moving Lagrangian boundary -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] in
/-- A set whose points in `{r > R}` lie in `L` is contained in `L ∪ {r ≤ R}`. -/
private theorem subset_union_setOf_le {R : ℝ} {L' : Set M}
    (hL' : ∀ x ∈ L', R < liouvilleRadialCoordinate Z W x → x ∈ L) :
    L' ⊆ L ∪ {x | liouvilleRadialCoordinate Z W x ≤ R} := by
  intro x hx
  rcases le_or_gt (liouvilleRadialCoordinate Z W x) R with hxR | hxR
  exacts [Or.inr hxR, Or.inl (hL' x hx hxR)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] in
/-- The points of `L ∪ {r ≤ R}` in `{r > R}` are those of `L`. -/
private theorem mem_of_mem_union_setOf_le {R : ℝ}
    (hx : x ∈ L ∪ {x | liouvilleRadialCoordinate Z W x ≤ R})
    (hxR : R < liouvilleRadialCoordinate Z W x) : x ∈ L :=
  hx.resolve_right hxR.not_ge

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] in
/-- If `L` is cylindrical on `{r > R}`, so is `L ∪ {r ≤ R}`. -/
private theorem union_setOf_le_cylindrical {R : ℝ}
    (hcyl : ∀ x ∈ L, R < liouvilleRadialCoordinate Z W x → ∀ t,
      R < liouvilleRadialCoordinate Z W (flowOf Z t x) → flowOf Z t x ∈ L) :
    ∀ x ∈ L ∪ {x | liouvilleRadialCoordinate Z W x ≤ R}, R < liouvilleRadialCoordinate Z W x →
      ∀ t, R < liouvilleRadialCoordinate Z W (flowOf Z t x) →
        flowOf Z t x ∈ L ∪ {x | liouvilleRadialCoordinate Z W x ≤ R} :=
  fun x hx hxR t htR ↦ Or.inl (hcyl x (mem_of_mem_union_setOf_le hx hxR) hxR t htR)

/-- If `L` is isotropic on `{r > R}`, so is `L ∪ {r ≤ R}`: near a point of `{r > R}`, which is
open, the two sets agree, so they have the same tangent cone there. -/
private theorem union_setOf_le_isotropic (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) {R : ℝ}
    (hiso : ∀ x ∈ L, R < liouvilleRadialCoordinate Z W x →
      ∀ v ∈ mtangentConeAt I L x, ∀ w ∈ mtangentConeAt I L x, ω.eval₂ x v w = 0) :
    ∀ x ∈ L ∪ {x | liouvilleRadialCoordinate Z W x ≤ R}, R < liouvilleRadialCoordinate Z W x →
      ∀ v ∈ mtangentConeAt I (L ∪ {x | liouvilleRadialCoordinate Z W x ≤ R}) x,
      ∀ w ∈ mtangentConeAt I (L ∪ {x | liouvilleRadialCoordinate Z W x ≤ R}) x,
        ω.eval₂ x v w = 0 := by
  intro x hx hxR v hv w hw
  have hsub : mtangentConeAt I (L ∪ {x | liouvilleRadialCoordinate Z W x ≤ R}) x ⊆
      mtangentConeAt I L x := by
    rw [← mtangentConeAt_inter_nhds ((isOpen_lt continuous_const
      (h.continuous_liouvilleRadialCoordinate hZ)).mem_nhds hxR)]
    refine mtangentConeAt_mono ?_ x
    rintro y ⟨hy, hyR⟩
    exact mem_of_mem_union_setOf_le hy hyR
  exact hiso x (mem_of_mem_union_setOf_le hx hxR) hxR v (hsub hv) w (hsub hw)

/-- **No escape for strips with moving Lagrangian boundary.** Let `r` be the radial coordinate of
a completion of the Liouville domain `W`, let `R ≥ 1`, and let `J_w` be a family of almost complex
structures depending on the point `w` of the strip which, on `{r > R}`, are of contact type,
`dr ∘ J_w = -α`, and tamed by `ω`. Let `L₀` and `L₁` be cylindrical and isotropic on `{r > R}`,
as in `TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_mapsTo_of_tendsto_strip_ends`,
and let `Λ₀ s` and `Λ₁ s`, `s ∈ ℝ`, be families of sets moving only in `{r ≤ R}`: their points in
`{r > R}` lie in `L₀` and `L₁`. This is the case for the images of `L₀` and `L₁` under a
Hamiltonian isotopy fixing `{r > R}`
(`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_mem_image_of_tendsto_chord_ends`).

Let `u` map each point `s` of the boundary line `ℑ z = 0` into `Λ₀ s` and each point `s + i` of
the line `ℑ z = 1` into `Λ₁ s`, with `r ∘ u` continuous on the closed strip `ℝ × [0, 1]`. Suppose
that at the points of the closed strip which it maps into `{r > R}`, `u` satisfies the
Cauchy--Riemann equation `∂ₜu = J_w(u) ∂ₛu`, `C²` in the interior and with a derivative `Du z`
within the closed strip on the boundary lines. Finally suppose that as `s → -∞` and `s → +∞` the
maps `t ↦ u (s + i t)` converge, jointly in `s` and `t ∈ [0, 1]`, to paths `p` and `q` lying in
`{r ≤ R}`. Then `u` maps the whole strip into `{r ≤ R}`. -/
theorem liouvilleRadialCoordinate_le_of_mem_of_tendsto_strip_ends
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val) {R : ℝ}
    (hR : 1 ≤ R) {L₀ L₁ : Set M} {Λ₀ Λ₁ : ℝ → Set M} {p q : ℝ → M}
    {Du : (z : ℂ) → ℂ →L[ℝ] TangentSpace I (u z)}
    (hJ : ∀ w x, R < liouvilleRadialCoordinate Z W x → ∀ v,
      mvfderiv I (liouvilleRadialCoordinate Z W) x (J w x v) = -α.val x ![v])
    (htame : ∀ w x, R < liouvilleRadialCoordinate Z W x → ∀ v, 0 ≤ ω.eval₂ x v (J w x v))
    (hcyl₀ : ∀ x ∈ L₀, R < liouvilleRadialCoordinate Z W x → ∀ t,
      R < liouvilleRadialCoordinate Z W (flowOf Z t x) → flowOf Z t x ∈ L₀)
    (hcyl₁ : ∀ x ∈ L₁, R < liouvilleRadialCoordinate Z W x → ∀ t,
      R < liouvilleRadialCoordinate Z W (flowOf Z t x) → flowOf Z t x ∈ L₁)
    (hiso₀ : ∀ x ∈ L₀, R < liouvilleRadialCoordinate Z W x →
      ∀ v ∈ mtangentConeAt I L₀ x, ∀ w ∈ mtangentConeAt I L₀ x, ω.eval₂ x v w = 0)
    (hiso₁ : ∀ x ∈ L₁, R < liouvilleRadialCoordinate Z W x →
      ∀ v ∈ mtangentConeAt I L₁ x, ∀ w ∈ mtangentConeAt I L₁ x, ω.eval₂ x v w = 0)
    (hΛ₀ : ∀ s, ∀ x ∈ Λ₀ s, R < liouvilleRadialCoordinate Z W x → x ∈ L₀)
    (hΛ₁ : ∀ s, ∀ x ∈ Λ₁ s, R < liouvilleRadialCoordinate Z W x → x ∈ L₁)
    (hf : ContinuousOn (liouvilleRadialCoordinate Z W ∘ u) (univ ×ℂ Icc 0 1))
    (hu : ∀ z : ℂ, 0 < z.im → z.im < 1 → R < liouvilleRadialCoordinate Z W (u z) →
      ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hCR : ∀ z : ℂ, 0 < z.im → z.im < 1 → R < liouvilleRadialCoordinate Z W (u z) →
      mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ) = J z (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)))
    (hDu : ∀ z : ℂ, (z.im = 0 ∨ z.im = 1) → R < liouvilleRadialCoordinate Z W (u z) →
      HasMFDerivWithinAt 𝓘(ℝ, ℂ) I u (univ ×ℂ Icc 0 1) z (Du z))
    (hCRbdry : ∀ z : ℂ, (z.im = 0 ∨ z.im = 1) → R < liouvilleRadialCoordinate Z W (u z) →
      Du z (Complex.I : ℂ) = J z (u z) (Du z 1))
    (hu₀ : ∀ z : ℂ, z.im = 0 → u z ∈ Λ₀ z.re) (hu₁ : ∀ z : ℂ, z.im = 1 → u z ∈ Λ₁ z.re)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (p t) ≤ R)
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (q t) ≤ R)
    (hup : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun s : ℝ × ℝ ↦ u (s.1 + s.2 * Complex.I))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 (p t)))
    (huq : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun s : ℝ × ℝ ↦ u (s.1 + s.2 * Complex.I))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 (q t)))
    (hz₀ : 0 ≤ z.im) (hz₁ : z.im ≤ 1) : liouvilleRadialCoordinate Z W (u z) ≤ R :=
  -- The boundary lines lie in the fixed sets `Lᵢ ∪ {r ≤ R}`, which are cylindrical and isotropic
  -- on `{r > R}` as the `Lᵢ` are.
  h.liouvilleRadialCoordinate_le_of_mapsTo_of_tendsto_strip_ends hZ hR hJ htame
    (union_setOf_le_cylindrical hcyl₀) (union_setOf_le_cylindrical hcyl₁)
    (union_setOf_le_isotropic h hZ hiso₀) (union_setOf_le_isotropic h hZ hiso₁) hf hu hCR hDu
    hCRbdry (fun z hz ↦ subset_union_setOf_le (hΛ₀ z.re) (hu₀ z hz))
    (fun z hz ↦ subset_union_setOf_le (hΛ₁ z.re) (hu₁ z hz)) hp hq hup huq hz₀ hz₁

/-- **No escape for continuation strips with moving Lagrangian boundary, for a pair disjoint at
infinity.** Let `r` be the radial coordinate of a completion of the Liouville domain `W`, let
`R ≥ 1`, and let `J_w` be a family of almost complex structures depending on the point `w` of the
strip which, on `{r > R}`, are of contact type, `dr ∘ J_w = -α`, and tamed by `ω`. Let `L₀` and
`L₁` be cylindrical and isotropic on `{r > R}`, without common point in `{r > R}`, and let
`Λ₀ s` and `Λ₁ s`, `s ∈ ℝ`, be families of sets whose points in `{r > R}` lie in `L₀` and `L₁`.

Let `u` map each point `s` of the boundary line `ℑ z = 0` into `Λ₀ s` and each point `s + i` of
the line `ℑ z = 1` into `Λ₁ s`, satisfy the Cauchy--Riemann equation `∂ₜu = J_w(u) ∂ₛu` at the
points of the closed strip which it maps into `{r > R}`, and converge as `s → -∞` and `s → +∞` to
paths `p` and `q`. If `p` is a chord from `Λ₀ a` to `Λ₁ a` and `q` a chord from `Λ₀ b` to `Λ₁ b`,
for some parameters `a` and `b`, of time-dependent vector fields `X_t` and `Y_t` vanishing on
`{r > R}`, then `u` maps the whole strip into the compact set `{r ≤ R}`. These are the
continuation strips whose boundary moves with the parameter `s` inside `{r ≤ R}`, between the
Floer complexes of `(Λ₀ a, Λ₁ a)` and `(Λ₀ b, Λ₁ b)`; the bound `R` depends only on the pair at
infinity and on the region where the data move. -/
theorem liouvilleRadialCoordinate_le_of_mem_of_tendsto_chord_ends
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val) {R : ℝ}
    (hR : 1 ≤ R) {L₀ L₁ : Set M} {Λ₀ Λ₁ : ℝ → Set M} {a b : ℝ} {p q : ℝ → M}
    {X Y : ℝ → (x : M) → TangentSpace I x} {Du : (z : ℂ) → ℂ →L[ℝ] TangentSpace I (u z)}
    (hJ : ∀ w x, R < liouvilleRadialCoordinate Z W x → ∀ v,
      mvfderiv I (liouvilleRadialCoordinate Z W) x (J w x v) = -α.val x ![v])
    (htame : ∀ w x, R < liouvilleRadialCoordinate Z W x → ∀ v, 0 ≤ ω.eval₂ x v (J w x v))
    (hcyl₀ : ∀ x ∈ L₀, R < liouvilleRadialCoordinate Z W x → ∀ t,
      R < liouvilleRadialCoordinate Z W (flowOf Z t x) → flowOf Z t x ∈ L₀)
    (hcyl₁ : ∀ x ∈ L₁, R < liouvilleRadialCoordinate Z W x → ∀ t,
      R < liouvilleRadialCoordinate Z W (flowOf Z t x) → flowOf Z t x ∈ L₁)
    (hiso₀ : ∀ x ∈ L₀, R < liouvilleRadialCoordinate Z W x →
      ∀ v ∈ mtangentConeAt I L₀ x, ∀ w ∈ mtangentConeAt I L₀ x, ω.eval₂ x v w = 0)
    (hiso₁ : ∀ x ∈ L₁, R < liouvilleRadialCoordinate Z W x →
      ∀ v ∈ mtangentConeAt I L₁ x, ∀ w ∈ mtangentConeAt I L₁ x, ω.eval₂ x v w = 0)
    (hL : ∀ x ∈ L₀, x ∈ L₁ → liouvilleRadialCoordinate Z W x ≤ R)
    (hΛ₀ : ∀ s, ∀ x ∈ Λ₀ s, R < liouvilleRadialCoordinate Z W x → x ∈ L₀)
    (hΛ₁ : ∀ s, ∀ x ∈ Λ₁ s, R < liouvilleRadialCoordinate Z W x → x ∈ L₁)
    (hf : ContinuousOn (liouvilleRadialCoordinate Z W ∘ u) (univ ×ℂ Icc 0 1))
    (hu : ∀ z : ℂ, 0 < z.im → z.im < 1 → R < liouvilleRadialCoordinate Z W (u z) →
      ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hCR : ∀ z : ℂ, 0 < z.im → z.im < 1 → R < liouvilleRadialCoordinate Z W (u z) →
      mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ) = J z (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)))
    (hDu : ∀ z : ℂ, (z.im = 0 ∨ z.im = 1) → R < liouvilleRadialCoordinate Z W (u z) →
      HasMFDerivWithinAt 𝓘(ℝ, ℂ) I u (univ ×ℂ Icc 0 1) z (Du z))
    (hCRbdry : ∀ z : ℂ, (z.im = 0 ∨ z.im = 1) → R < liouvilleRadialCoordinate Z W (u z) →
      Du z (Complex.I : ℂ) = J z (u z) (Du z 1))
    (hu₀ : ∀ z : ℂ, z.im = 0 → u z ∈ Λ₀ z.re) (hu₁ : ∀ z : ℂ, z.im = 1 → u z ∈ Λ₁ z.re)
    (hX : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, R < liouvilleRadialCoordinate Z W x → X t x = 0)
    (hY : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, R < liouvilleRadialCoordinate Z W x → Y t x = 0)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I p (Icc 0 1) t ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (p t))))
    (hq : ∀ t ∈ Icc (0 : ℝ) 1,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I q (Icc 0 1) t ((1 : ℝ →L[ℝ] ℝ).smulRight (Y t (q t))))
    (hp₀ : p 0 ∈ Λ₀ a) (hp₁ : p 1 ∈ Λ₁ a) (hq₀ : q 0 ∈ Λ₀ b) (hq₁ : q 1 ∈ Λ₁ b)
    (hup : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun s : ℝ × ℝ ↦ u (s.1 + s.2 * Complex.I))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 (p t)))
    (huq : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun s : ℝ × ℝ ↦ u (s.1 + s.2 * Complex.I))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 (q t)))
    (hz₀ : 0 ≤ z.im) (hz₁ : z.im ≤ 1) : liouvilleRadialCoordinate Z W (u z) ≤ R := by
  -- The fixed sets `Lᵢ ∪ {r ≤ R}` contain every `Λᵢ s`, and still have no common point in
  -- `{r > R}`.
  have hL' : ∀ x ∈ L₀ ∪ {x | liouvilleRadialCoordinate Z W x ≤ R},
      x ∈ L₁ ∪ {x | liouvilleRadialCoordinate Z W x ≤ R} → liouvilleRadialCoordinate Z W x ≤ R :=
    fun x hx₀ hx₁ ↦ not_lt.1 fun hxR ↦ (hL x (mem_of_mem_union_setOf_le hx₀ hxR)
      (mem_of_mem_union_setOf_le hx₁ hxR)).not_gt hxR
  exact h.liouvilleRadialCoordinate_le_of_mapsTo_of_tendsto_chord_ends hZ hR hJ htame
    (union_setOf_le_cylindrical hcyl₀) (union_setOf_le_cylindrical hcyl₁)
    (union_setOf_le_isotropic h hZ hiso₀) (union_setOf_le_isotropic h hZ hiso₁) hL' hf hu hCR
    hDu hCRbdry (fun z hz ↦ subset_union_setOf_le (hΛ₀ z.re) (hu₀ z hz))
    (fun z hz ↦ subset_union_setOf_le (hΛ₁ z.re) (hu₁ z hz)) hX hY hp hq
    (subset_union_setOf_le (hΛ₀ a) hp₀) (subset_union_setOf_le (hΛ₁ a) hp₁)
    (subset_union_setOf_le (hΛ₀ b) hq₀) (subset_union_setOf_le (hΛ₁ b) hq₁) hup huq hz₀ hz₁

/-- **No escape for continuation strips with boundary on a compactly supported isotopy.** Let `r`
be the radial coordinate of a completion of the Liouville domain `W`, let `R ≥ 1`, and let `J_w`
be a family of almost complex structures depending on the point `w` of the strip which, on
`{r > R}`, are of contact type, `dr ∘ J_w = -α`, and tamed by `ω`. Let `L₀` and `L₁` be
cylindrical and isotropic on `{r > R}`, without common point in `{r > R}`, and let `φ₀ s` and
`φ₁ s`, `s ∈ ℝ`, be injective maps of `M` fixing every point of `{r > R}`. Such are the maps
`x ↦ Φ (β s, x)` for a time reparametrization `β` and a `C¹` diffeotopy `Φ` whose velocity field
vanishes at each point of `{r > R}` for all times
(`TauCeti.Diffeotopy.apply_eq_self_of_velocity_eq_zero`), as for an isotopy generated by
Hamiltonians constant on `{r > R}`.

Let `u` map each point `s` of the boundary line `ℑ z = 0` into `φ₀ s (L₀)` and each point `s + i`
of the line `ℑ z = 1` into `φ₁ s (L₁)`, satisfy the Cauchy--Riemann equation
`∂ₜu = J_w(u) ∂ₛu` at the points of the closed strip which it maps into `{r > R}`, and converge
as `s → -∞` and `s → +∞` to paths `p` and `q`. If `p` is a chord from `φ₀ a (L₀)` to `φ₁ a (L₁)`
and `q` a chord from `φ₀ b (L₀)` to `φ₁ b (L₁)` of time-dependent vector fields `X_t` and `Y_t`
vanishing on `{r > R}`, then `u` maps the whole strip into the compact set `{r ≤ R}`. An
injective map fixing `{r > R}` pointwise maps no point of `{r ≤ R}` into `{r > R}`, so the moved
sets `φᵢ s (Lᵢ)` agree with `Lᵢ` on `{r > R}`. -/
theorem liouvilleRadialCoordinate_le_of_mem_image_of_tendsto_chord_ends
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val) {R : ℝ}
    (hR : 1 ≤ R) {L₀ L₁ : Set M} {φ₀ φ₁ : ℝ → M → M} {a b : ℝ} {p q : ℝ → M}
    {X Y : ℝ → (x : M) → TangentSpace I x} {Du : (z : ℂ) → ℂ →L[ℝ] TangentSpace I (u z)}
    (hJ : ∀ w x, R < liouvilleRadialCoordinate Z W x → ∀ v,
      mvfderiv I (liouvilleRadialCoordinate Z W) x (J w x v) = -α.val x ![v])
    (htame : ∀ w x, R < liouvilleRadialCoordinate Z W x → ∀ v, 0 ≤ ω.eval₂ x v (J w x v))
    (hcyl₀ : ∀ x ∈ L₀, R < liouvilleRadialCoordinate Z W x → ∀ t,
      R < liouvilleRadialCoordinate Z W (flowOf Z t x) → flowOf Z t x ∈ L₀)
    (hcyl₁ : ∀ x ∈ L₁, R < liouvilleRadialCoordinate Z W x → ∀ t,
      R < liouvilleRadialCoordinate Z W (flowOf Z t x) → flowOf Z t x ∈ L₁)
    (hiso₀ : ∀ x ∈ L₀, R < liouvilleRadialCoordinate Z W x →
      ∀ v ∈ mtangentConeAt I L₀ x, ∀ w ∈ mtangentConeAt I L₀ x, ω.eval₂ x v w = 0)
    (hiso₁ : ∀ x ∈ L₁, R < liouvilleRadialCoordinate Z W x →
      ∀ v ∈ mtangentConeAt I L₁ x, ∀ w ∈ mtangentConeAt I L₁ x, ω.eval₂ x v w = 0)
    (hL : ∀ x ∈ L₀, x ∈ L₁ → liouvilleRadialCoordinate Z W x ≤ R)
    (hφ₀ : ∀ s, Function.Injective (φ₀ s)) (hφ₁ : ∀ s, Function.Injective (φ₁ s))
    (hφ₀R : ∀ s x, R < liouvilleRadialCoordinate Z W x → φ₀ s x = x)
    (hφ₁R : ∀ s x, R < liouvilleRadialCoordinate Z W x → φ₁ s x = x)
    (hf : ContinuousOn (liouvilleRadialCoordinate Z W ∘ u) (univ ×ℂ Icc 0 1))
    (hu : ∀ z : ℂ, 0 < z.im → z.im < 1 → R < liouvilleRadialCoordinate Z W (u z) →
      ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hCR : ∀ z : ℂ, 0 < z.im → z.im < 1 → R < liouvilleRadialCoordinate Z W (u z) →
      mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ) = J z (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)))
    (hDu : ∀ z : ℂ, (z.im = 0 ∨ z.im = 1) → R < liouvilleRadialCoordinate Z W (u z) →
      HasMFDerivWithinAt 𝓘(ℝ, ℂ) I u (univ ×ℂ Icc 0 1) z (Du z))
    (hCRbdry : ∀ z : ℂ, (z.im = 0 ∨ z.im = 1) → R < liouvilleRadialCoordinate Z W (u z) →
      Du z (Complex.I : ℂ) = J z (u z) (Du z 1))
    (hu₀ : ∀ z : ℂ, z.im = 0 → u z ∈ φ₀ z.re '' L₀)
    (hu₁ : ∀ z : ℂ, z.im = 1 → u z ∈ φ₁ z.re '' L₁)
    (hX : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, R < liouvilleRadialCoordinate Z W x → X t x = 0)
    (hY : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, R < liouvilleRadialCoordinate Z W x → Y t x = 0)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I p (Icc 0 1) t ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (p t))))
    (hq : ∀ t ∈ Icc (0 : ℝ) 1,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I q (Icc 0 1) t ((1 : ℝ →L[ℝ] ℝ).smulRight (Y t (q t))))
    (hp₀ : p 0 ∈ φ₀ a '' L₀) (hp₁ : p 1 ∈ φ₁ a '' L₁) (hq₀ : q 0 ∈ φ₀ b '' L₀)
    (hq₁ : q 1 ∈ φ₁ b '' L₁)
    (hup : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun s : ℝ × ℝ ↦ u (s.1 + s.2 * Complex.I))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 (p t)))
    (huq : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun s : ℝ × ℝ ↦ u (s.1 + s.2 * Complex.I))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 (q t)))
    (hz₀ : 0 ≤ z.im) (hz₁ : z.im ≤ 1) : liouvilleRadialCoordinate Z W (u z) ≤ R := by
  -- A point `x = φ s x` of `φ s (L)` in `{r > R}` lies in `L`, by injectivity of `φ s`.
  have himage {φ : ℝ → M → M} {L : Set M} (hφ : ∀ s, Function.Injective (φ s))
      (hφR : ∀ s x, R < liouvilleRadialCoordinate Z W x → φ s x = x) (s : ℝ) :
      ∀ x ∈ φ s '' L, R < liouvilleRadialCoordinate Z W x → x ∈ L := by
    intro x hx hxR
    rw [← hφR s x hxR] at hx
    exact (hφ s).mem_set_image.1 hx
  exact h.liouvilleRadialCoordinate_le_of_mem_of_tendsto_chord_ends hZ hR hJ htame hcyl₀ hcyl₁
    hiso₀ hiso₁ hL (himage hφ₀ hφ₀R) (himage hφ₁ hφ₁R) hf hu hCR hDu hCRbdry hu₀ hu₁ hX hY hp hq
    hp₀ hp₁ hq₀ hq₁ hup huq hz₀ hz₁

end IsLiouvilleCompletion

end TauCeti
