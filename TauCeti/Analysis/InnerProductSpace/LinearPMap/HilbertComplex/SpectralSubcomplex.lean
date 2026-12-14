/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.HilbertComplex.Laplacian
public import TauCeti.LinearAlgebra.LinearPMap.PointSpectralSubspace

/-!
# The spectral subcomplexes of a Hilbert complex

Let `d₀ : E →ₗ.[𝕜] F`, `d₁ : F →ₗ.[𝕜] G` and `d₂ : G →ₗ.[𝕜] K` be partial linear maps between
inner product spaces, `E`, `F` and `G` complete, with `d₀` and `d₁` densely defined, `d₂`
arbitrary, and `range d₀ ≤ ker d₁` and `range d₁ ≤ ker d₂`: two consecutive
segments of a Hilbert complex, such as the `L²` de Rham complex or Witten's deformation
`d_t = e^{-t f} d e^{t f}` of it. They have the Laplacians (`LinearPMap.hodgeLaplacian`)

`Δ_F = d₀†† d₀† + d₁† d₁` on `F`, `Δ_G = d₁†† d₁† + d₂† d₂` on `G`.

This file shows that, for `d₁` closed, **the differential and its adjoint commute with the
Laplacians**: if `u` lies in the domain of `Δ_F` and `Δ_F u` in that of `d₁`, then `d₁ u` lies in
the domain of `Δ_G` and `Δ_G (d₁ u) = d₁ (Δ_F u)`
(`LinearPMap.mem_graph_hodgeLaplacian_of_mem_graph`). Indeed `d₁ d₁† d₁ u = d₁ Δ_F u`, since
`d₀†† d₀† u` lies in the closure of the range of `d₀`, hence in the kernel of the closed map `d₁`,
while `d₂ d₁ u = 0`. Dually `Δ_F (d₁† w) = d₁† (Δ_G w)`
(`LinearPMap.mem_graph_hodgeLaplacian_of_mem_graph_adjoint`), since the adjoint maps also form a
complex, `range d₁† ≤ ker d₀†` (`LinearPMap.range_adjoint_le_ker_adjoint`, in
`TauCeti.Analysis.InnerProductSpace.LinearPMap.HilbertComplex.Basic`).

Consequently `d₁` sends eigenvectors of `Δ_F` to eigenvectors of `Δ_G` with the same eigenvalue,
and `d₁†` sends those of `Δ_G` to those of `Δ_F`. So for every set `Ω` of reals, `d₁` maps the
point-spectral subspace of `Δ_F` selected by `Ω` (`LinearPMap.pointSpectralSubspace`, the span of
the eigenvectors with eigenvalue in `Ω`) into that of `Δ_G`, and `d₁†` maps back
(`LinearPMap.mem_pointSpectralSubspace_hodgeLaplacian_of_mem_graph` and
`LinearPMap.mem_pointSpectralSubspace_hodgeLaplacian_of_mem_graph_adjoint`): these subspaces form
a subcomplex. For the Witten complex and `Ω = [0, ε)` it is the subcomplex spanned by the
eigenforms of small eigenvalue of the Witten Laplacian, the *small complex* of Witten's analytic
approach to Morse theory.

The part of the subcomplex away from the eigenvalue `0` is **acyclic**: if `0 ∉ Ω`, every vector
of the point-spectral subspace of `Δ_G` selected by `Ω` killed by `d₂` is `d₁ v` for a vector `v`
of the point-spectral subspace of `Δ_F` selected by `Ω`
(`LinearPMap.exists_mem_pointSpectralSubspace_hodgeLaplacian_mem_graph_of_mem_ker`), and dually
for the adjoint complex
(`LinearPMap.exists_mem_pointSpectralSubspace_hodgeLaplacian_mem_graph_adjoint_of_mem_ker`). For an
eigenvector `u` of `Δ_G` with eigenvalue `μ ≠ 0`, the vector `v = μ⁻¹ d₁† u` is an eigenvector of
`Δ_F` with `d₁ v = u - μ⁻¹ d₂† d₂ u`, so the point-spectral subspace of `Δ_G` lies in the image
under `d₁` of that of `Δ_F` plus `range d₂†`
(`LinearPMap.pointSpectralSubspace_hodgeLaplacian_le_map_sup_range_adjoint`, dually
`LinearPMap.pointSpectralSubspace_hodgeLaplacian_le_map_adjoint_sup_range_adjoint_adjoint`). For
`u` in it with `d₂ u = 0`, the correction lies in `range d₂† ⊓ ker d₂ = 0`
(`LinearPMap.disjoint_range_adjoint_ker`).
On the other hand the harmonic space, which represents the reduced cohomology
(`LinearPMap.harmonicSpaceEquivReducedCohomology`), is the kernel of the Laplacian, so it lies in
the spectral subcomplex whenever `0 ∈ Ω`
(`LinearPMap.harmonicSpace_le_pointSpectralSubspace_hodgeLaplacian`).

## Main results

* `LinearPMap.mem_graph_hodgeLaplacian_of_mem_graph`: `Δ_G (d₁ u) = d₁ (Δ_F u)`.
* `LinearPMap.mem_graph_hodgeLaplacian_of_mem_graph_adjoint`: `Δ_F (d₁† w) = d₁† (Δ_G w)`.
* `LinearPMap.mem_pointSpectralSubspace_hodgeLaplacian_of_mem_graph`,
  `LinearPMap.mem_pointSpectralSubspace_hodgeLaplacian_of_mem_graph_adjoint`: `d₁` and `d₁†` map
  point-spectral subspaces of the Laplacians into each other.
* `LinearPMap.pointSpectralSubspace_hodgeLaplacian_le_map_sup_range_adjoint`,
  `LinearPMap.pointSpectralSubspace_hodgeLaplacian_le_map_adjoint_sup_range_adjoint_adjoint`:
  away from the eigenvalue `0` the point-spectral subspaces split into an exact and a coexact part.
* `LinearPMap.exists_mem_pointSpectralSubspace_hodgeLaplacian_mem_graph_of_mem_ker`,
  `LinearPMap.exists_mem_pointSpectralSubspace_hodgeLaplacian_mem_graph_adjoint_of_mem_ker`:
  away from the eigenvalue `0` the spectral subcomplex and its adjoint are acyclic.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2
  (the eigenforms of small eigenvalue as a subcomplex computing the cohomology).
* B. Helffer, J. Sjöstrand, *Puits multiples en mécanique semi-classique IV : étude du complexe de
  Witten*, Comm. Partial Differential Equations **10** (1985), 245–340 (the spectral subcomplex).
* J. Brüning, M. Lesch, *Hilbert complexes*, J. Funct. Anal. 108 (1992), §2.
-/

public section

open scoped LinearPMap

namespace LinearPMap

variable {𝕜 E F G K : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
  {d₀ : E →ₗ.[𝕜] F} {d₁ : F →ₗ.[𝕜] G} {d₂ : G →ₗ.[𝕜] K}

/-! ### The differential and its adjoint commute with the Laplacians -/

/-- **The differential commutes with the Laplacians.** In two consecutive segments
`range d₀ ≤ ker d₁`, `range d₁ ≤ ker d₂` of a Hilbert complex, with `d₀` densely defined and
`d₁` closed and densely defined, let `u` lie in the domain of the Laplacian
`Δ_F = d₀†† d₀† + d₁† d₁` with `w = Δ_F u` in the domain of `d₁`. Then `v = d₁ u` lies in the
domain of the Laplacian `Δ_G = d₁†† d₁† + d₂† d₂`, and `Δ_G v = d₁ w`. -/
theorem mem_graph_hodgeLaplacian_of_mem_graph (hd₀ : Dense (d₀.domain : Set E))
    (hc₁ : d₁.IsClosed) (hd₁ : Dense (d₁.domain : Set F))
    (h₀₁ : LinearMap.range d₀.toFun ≤ d₁.ker) (h₁₂ : LinearMap.range d₁.toFun ≤ d₂.ker)
    {u w : F} {v z : G} (hΔ : (u, w) ∈ (hodgeLaplacian d₀ d₁).graph) (hu : (u, v) ∈ d₁.graph)
    (hw : (w, z) ∈ d₁.graph) : (v, z) ∈ (hodgeLaplacian d₁ d₂).graph := by
  obtain ⟨a, b, v', c, -, hab, huv', hv'c, rfl⟩ := mem_graph_hodgeLaplacian_iff.1 hΔ
  obtain rfl : v' = v := d₁.mem_graph_snd_inj huv' hu rfl
  -- `b = d₀†† d₀† u` lies in `ker d₁`, so `d₁ (d₁† v) = d₁ (b + d₁† v) = z`.
  have hb : (b, (0 : G)) ∈ d₁.graph := (mem_ker_iff_mem_graph d₁).1
    (range_adjoint_adjoint_le_ker hd₀ hc₁ h₀₁ (mem_range_iff.2 ⟨a, hab⟩))
  have hcz : (c, z) ∈ d₁.graph := by simpa using d₁.graph.sub_mem hw hb
  -- `v = d₁ u` lies in `ker d₂`.
  have hv : (v', (0 : K)) ∈ d₂.graph := (mem_ker_iff_mem_graph d₂).1
    (h₁₂ (mem_range_iff.2 ⟨u, hu⟩))
  refine mem_graph_hodgeLaplacian_iff.2 ⟨c, z, 0, 0, hv'c, ?_, hv, d₂†.graph.zero_mem, add_zero z⟩
  rwa [adjoint_adjoint hc₁ hd₁]

/-- **The adjoint differential commutes with the Laplacians.** In two consecutive segments
`range d₀ ≤ ker d₁`, `range d₁ ≤ ker d₂` of a Hilbert complex, with `d₀` densely defined and `d₁`
closed and densely defined, let `w` lie in the domain of the Laplacian
`Δ_G = d₁†† d₁† + d₂† d₂` with `z = Δ_G w` in the domain of `d₁†`. Then `x = d₁† w` lies in the
domain of the Laplacian `Δ_F = d₀†† d₀† + d₁† d₁`, and `Δ_F x = d₁† z`. -/
theorem mem_graph_hodgeLaplacian_of_mem_graph_adjoint (hd₀ : Dense (d₀.domain : Set E))
    (hc₁ : d₁.IsClosed) (hd₁ : Dense (d₁.domain : Set F))
    (h₀₁ : LinearMap.range d₀.toFun ≤ d₁.ker) (h₁₂ : LinearMap.range d₁.toFun ≤ d₂.ker)
    {w z : G} {x y : F} (hΔ : (w, z) ∈ (hodgeLaplacian d₁ d₂).graph) (hw : (w, x) ∈ d₁†.graph)
    (hz : (z, y) ∈ d₁†.graph) : (x, y) ∈ (hodgeLaplacian d₀ d₁).graph := by
  obtain ⟨x', b, v, c, hwx', hx'b, -, hvc, rfl⟩ := mem_graph_hodgeLaplacian_iff.1 hΔ
  obtain rfl : x' = x := d₁†.mem_graph_snd_inj hwx' hw rfl
  rw [adjoint_adjoint hc₁ hd₁] at hx'b
  -- `c = d₂† d₂ w` lies in `ker d₁†`, so `d₁† (d₁ x) = d₁† (d₁ x + c) = y`.
  have hc : (c, (0 : F)) ∈ d₁†.graph := (mem_ker_iff_mem_graph d₁†).1
    (range_adjoint_le_ker_adjoint hd₁ h₁₂ (mem_range_iff.2 ⟨v, hvc⟩))
  have hby : (b, y) ∈ d₁†.graph := by simpa using d₁†.graph.sub_mem hz hc
  -- `x = d₁† w` lies in `ker d₀†`.
  have hx : (x', (0 : E)) ∈ d₀†.graph := (mem_ker_iff_mem_graph d₀†).1
    (range_adjoint_le_ker_adjoint hd₀ h₀₁ (mem_range_iff.2 ⟨w, hw⟩))
  exact mem_graph_hodgeLaplacian_iff.2
    ⟨0, 0, b, y, hx, d₀††.graph.zero_mem, hx'b, hby, zero_add y⟩

/-! ### Eigenvectors and point-spectral subspaces -/

/-- **The differential preserves eigenvectors of the Laplacians.** Under the hypotheses of
`LinearPMap.mem_graph_hodgeLaplacian_of_mem_graph`, if `Δ_F u = μ • u` then
`Δ_G (d₁ u) = μ • d₁ u`. -/
theorem mem_graph_hodgeLaplacian_smul_of_mem_graph (hd₀ : Dense (d₀.domain : Set E))
    (hc₁ : d₁.IsClosed) (hd₁ : Dense (d₁.domain : Set F))
    (h₀₁ : LinearMap.range d₀.toFun ≤ d₁.ker) (h₁₂ : LinearMap.range d₁.toFun ≤ d₂.ker) {μ : 𝕜}
    {u : F} {v : G} (hΔ : (u, μ • u) ∈ (hodgeLaplacian d₀ d₁).graph) (hu : (u, v) ∈ d₁.graph) :
    (v, μ • v) ∈ (hodgeLaplacian d₁ d₂).graph :=
  mem_graph_hodgeLaplacian_of_mem_graph hd₀ hc₁ hd₁ h₀₁ h₁₂ hΔ hu (d₁.graph.smul_mem μ hu)

/-- **The adjoint differential preserves eigenvectors of the Laplacians.** Under the hypotheses of
`LinearPMap.mem_graph_hodgeLaplacian_of_mem_graph_adjoint`, if `Δ_G w = μ • w` then
`Δ_F (d₁† w) = μ • d₁† w`. -/
theorem mem_graph_hodgeLaplacian_smul_of_mem_graph_adjoint (hd₀ : Dense (d₀.domain : Set E))
    (hc₁ : d₁.IsClosed) (hd₁ : Dense (d₁.domain : Set F))
    (h₀₁ : LinearMap.range d₀.toFun ≤ d₁.ker) (h₁₂ : LinearMap.range d₁.toFun ≤ d₂.ker) {μ : 𝕜}
    {w : G} {x : F} (hΔ : (w, μ • w) ∈ (hodgeLaplacian d₁ d₂).graph) (hw : (w, x) ∈ d₁†.graph) :
    (x, μ • x) ∈ (hodgeLaplacian d₀ d₁).graph :=
  mem_graph_hodgeLaplacian_of_mem_graph_adjoint hd₀ hc₁ hd₁ h₀₁ h₁₂ hΔ hw
    (d₁†.graph.smul_mem μ hw)

/-- **The spectral subcomplex.** Under the hypotheses of
`LinearPMap.mem_graph_hodgeLaplacian_of_mem_graph`, the differential `d₁` maps the point-spectral
subspace of `Δ_F` selected by `Ω` into that of `Δ_G`. -/
theorem mem_pointSpectralSubspace_hodgeLaplacian_of_mem_graph (hd₀ : Dense (d₀.domain : Set E))
    (hc₁ : d₁.IsClosed) (hd₁ : Dense (d₁.domain : Set F))
    (h₀₁ : LinearMap.range d₀.toFun ≤ d₁.ker) (h₁₂ : LinearMap.range d₁.toFun ≤ d₂.ker)
    {Ω : Set ℝ} {u : F} {v : G} (hu : u ∈ (hodgeLaplacian d₀ d₁).pointSpectralSubspace Ω)
    (huv : (u, v) ∈ d₁.graph) : v ∈ (hodgeLaplacian d₁ d₂).pointSpectralSubspace Ω :=
  mem_pointSpectralSubspace_of_intertwines hodgeLaplacian_domain_le_domain
    (fun _ _ _ _ hΔ hxy ↦ mem_graph_hodgeLaplacian_smul_of_mem_graph hd₀ hc₁ hd₁ h₀₁ h₁₂ hΔ hxy)
    hu huv

/-- **The adjoint spectral subcomplex.** Under the hypotheses of
`LinearPMap.mem_graph_hodgeLaplacian_of_mem_graph_adjoint`, the adjoint `d₁†` maps the
point-spectral subspace of `Δ_G` selected by `Ω` into that of `Δ_F`. -/
theorem mem_pointSpectralSubspace_hodgeLaplacian_of_mem_graph_adjoint
    (hd₀ : Dense (d₀.domain : Set E)) (hc₁ : d₁.IsClosed) (hd₁ : Dense (d₁.domain : Set F))
    (h₀₁ : LinearMap.range d₀.toFun ≤ d₁.ker) (h₁₂ : LinearMap.range d₁.toFun ≤ d₂.ker)
    {Ω : Set ℝ} {w : G} {x : F} (hw : w ∈ (hodgeLaplacian d₁ d₂).pointSpectralSubspace Ω)
    (hwx : (w, x) ∈ d₁†.graph) : x ∈ (hodgeLaplacian d₀ d₁).pointSpectralSubspace Ω :=
  mem_pointSpectralSubspace_of_intertwines hodgeLaplacian_domain_le_adjoint_domain
    (fun _ _ _ _ hΔ hxy ↦
      mem_graph_hodgeLaplacian_smul_of_mem_graph_adjoint hd₀ hc₁ hd₁ h₀₁ h₁₂ hΔ hxy)
    hw hwx

omit [CompleteSpace G] in
/-- The harmonic space lies in every point-spectral subspace of the Laplacian selected by a set
containing `0`: it is the kernel of the Laplacian (`LinearPMap.ker_hodgeLaplacian`). -/
theorem harmonicSpace_le_pointSpectralSubspace_hodgeLaplacian (hc₀ : d₀.IsClosable)
    (hd₁ : Dense (d₁.domain : Set F)) {Ω : Set ℝ} (hΩ : 0 ∈ Ω) :
    harmonicSpace d₀ d₁ ≤ (hodgeLaplacian d₀ d₁).pointSpectralSubspace Ω := by
  intro u hu
  rw [← ker_hodgeLaplacian hc₀ hd₁, mem_ker_iff_mem_graph] at hu
  exact mem_pointSpectralSubspace_of_mem_graph hΩ (by simpa using hu)

/-! ### Acyclicity away from the eigenvalue `0` -/

/-- **Spectral decomposition away from `0`.** Under the hypotheses of
`LinearPMap.mem_graph_hodgeLaplacian_of_mem_graph_adjoint`, let `0 ∉ Ω`. Every vector of the
point-spectral subspace of `Δ_G` selected by `Ω` is `d₁ v + g` with `v` in the point-spectral
subspace of `Δ_F` selected by `Ω` and `g ∈ range d₂†`: for an eigenvector `u` with eigenvalue
`μ ≠ 0`, the vector `v = μ⁻¹ d₁† u` has `d₁ v = μ⁻¹ d₁ d₁† u = u - μ⁻¹ d₂† d₂ u`. -/
theorem pointSpectralSubspace_hodgeLaplacian_le_map_sup_range_adjoint
    (hd₀ : Dense (d₀.domain : Set E)) (hc₁ : d₁.IsClosed) (hd₁ : Dense (d₁.domain : Set F))
    (h₀₁ : LinearMap.range d₀.toFun ≤ d₁.ker) (h₁₂ : LinearMap.range d₁.toFun ≤ d₂.ker)
    {Ω : Set ℝ} (hΩ : 0 ∉ Ω) :
    (hodgeLaplacian d₁ d₂).pointSpectralSubspace Ω ≤
      (d₁.graph ⊓ ((hodgeLaplacian d₀ d₁).pointSpectralSubspace Ω).comap
        (LinearMap.fst 𝕜 F G)).map (LinearMap.snd 𝕜 F G) ⊔ LinearMap.range d₂†.toFun := by
  refine pointSpectralSubspace_le_iff.2 fun μ hμ u hΔ ↦ ?_
  have hμ0 : (μ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 (ne_of_mem_of_not_mem hμ hΩ)
  obtain ⟨a, b, v, c, hua, hab, -, hvc, hbc⟩ := mem_graph_hodgeLaplacian_iff.1 hΔ
  rw [adjoint_adjoint hc₁ hd₁] at hab
  have ha := mem_graph_hodgeLaplacian_smul_of_mem_graph_adjoint hd₀ hc₁ hd₁ h₀₁ h₁₂ hΔ hua
  have hu : u = (μ : 𝕜)⁻¹ • b + (μ : 𝕜)⁻¹ • c := by
    rw [← smul_add, hbc, inv_smul_smul₀ hμ0]
  rw [hu]
  refine Submodule.add_mem_sup ⟨((μ : 𝕜)⁻¹ • a, (μ : 𝕜)⁻¹ • b),
    ⟨d₁.graph.smul_mem _ hab, mem_pointSpectralSubspace_of_mem_graph hμ ?_⟩, rfl⟩
    (Submodule.smul_mem _ _ (mem_range_iff.2 ⟨v, hvc⟩))
  simpa [smul_comm (μ : 𝕜)] using (hodgeLaplacian d₀ d₁).graph.smul_mem (μ : 𝕜)⁻¹ ha

/-- **Adjoint spectral decomposition away from `0`.** Under the hypotheses of
`LinearPMap.mem_graph_hodgeLaplacian_of_mem_graph`, let `0 ∉ Ω`. Every vector of the
point-spectral subspace of `Δ_F` selected by `Ω` is `d₁† v + g` with `v` in the point-spectral
subspace of `Δ_G` selected by `Ω` and `g ∈ range d₀††`: for an eigenvector `u` with eigenvalue
`μ ≠ 0`, the vector `v = μ⁻¹ d₁ u` has `d₁† v = μ⁻¹ d₁† d₁ u = u - μ⁻¹ d₀†† d₀† u`. -/
theorem pointSpectralSubspace_hodgeLaplacian_le_map_adjoint_sup_range_adjoint_adjoint
    (hd₀ : Dense (d₀.domain : Set E)) (hc₁ : d₁.IsClosed) (hd₁ : Dense (d₁.domain : Set F))
    (h₀₁ : LinearMap.range d₀.toFun ≤ d₁.ker) (h₁₂ : LinearMap.range d₁.toFun ≤ d₂.ker)
    {Ω : Set ℝ} (hΩ : 0 ∉ Ω) :
    (hodgeLaplacian d₀ d₁).pointSpectralSubspace Ω ≤
      (d₁†.graph ⊓ ((hodgeLaplacian d₁ d₂).pointSpectralSubspace Ω).comap
        (LinearMap.fst 𝕜 G F)).map (LinearMap.snd 𝕜 G F) ⊔ LinearMap.range d₀††.toFun := by
  refine pointSpectralSubspace_le_iff.2 fun μ hμ u hΔ ↦ ?_
  have hμ0 : (μ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 (ne_of_mem_of_not_mem hμ hΩ)
  obtain ⟨a, b, v, c, -, hab, huv, hvc, hbc⟩ := mem_graph_hodgeLaplacian_iff.1 hΔ
  have hv := mem_graph_hodgeLaplacian_smul_of_mem_graph hd₀ hc₁ hd₁ h₀₁ h₁₂ hΔ huv
  have hu : u = (μ : 𝕜)⁻¹ • c + (μ : 𝕜)⁻¹ • b := by
    rw [← smul_add, add_comm, hbc, inv_smul_smul₀ hμ0]
  rw [hu]
  refine Submodule.add_mem_sup ⟨((μ : 𝕜)⁻¹ • v, (μ : 𝕜)⁻¹ • c),
    ⟨d₁†.graph.smul_mem _ hvc, mem_pointSpectralSubspace_of_mem_graph hμ ?_⟩, rfl⟩
    (Submodule.smul_mem _ _ (mem_range_iff.2 ⟨a, hab⟩))
  simpa [smul_comm (μ : 𝕜)] using (hodgeLaplacian d₁ d₂).graph.smul_mem (μ : 𝕜)⁻¹ hv

/-- **The spectral subcomplex is acyclic away from `0`.** Under the hypotheses of
`LinearPMap.mem_graph_hodgeLaplacian_of_mem_graph_adjoint`, let `0 ∉ Ω`. Every vector `u` of the
point-spectral subspace of `Δ_G` selected by `Ω` with `d₂ u = 0` is `d₁ v` for a vector `v` of the
point-spectral subspace of `Δ_F` selected by `Ω`. -/
theorem exists_mem_pointSpectralSubspace_hodgeLaplacian_mem_graph_of_mem_ker
    (hd₀ : Dense (d₀.domain : Set E)) (hc₁ : d₁.IsClosed) (hd₁ : Dense (d₁.domain : Set F))
    (h₀₁ : LinearMap.range d₀.toFun ≤ d₁.ker) (h₁₂ : LinearMap.range d₁.toFun ≤ d₂.ker)
    {Ω : Set ℝ} (hΩ : 0 ∉ Ω) {u : G} (hu : u ∈ (hodgeLaplacian d₁ d₂).pointSpectralSubspace Ω)
    (hu₂ : u ∈ d₂.ker) :
    ∃ v ∈ (hodgeLaplacian d₀ d₁).pointSpectralSubspace Ω, (v, u) ∈ d₁.graph := by
  obtain ⟨y, ⟨⟨v, y'⟩, ⟨hvy, hv⟩, rfl⟩, g, hg, rfl⟩ := Submodule.mem_sup.1
    (pointSpectralSubspace_hodgeLaplacian_le_map_sup_range_adjoint hd₀ hc₁ hd₁ h₀₁ h₁₂ hΩ hu)
  -- The correction `g` lies in `range d₂† ⊓ ker d₂`, which is zero.
  have hgker : g ∈ d₂.ker := by
    simpa using d₂.ker.sub_mem hu₂ (h₁₂ (mem_range_iff.2 ⟨v, hvy⟩))
  have hg0 : g = 0 := Submodule.disjoint_def.1 (disjoint_range_adjoint_ker d₂) g hg hgker
  exact ⟨v, hv, by simpa [hg0] using hvy⟩

/-- **The adjoint spectral subcomplex is acyclic away from `0`.** Under the hypotheses of
`LinearPMap.mem_graph_hodgeLaplacian_of_mem_graph`, let `0 ∉ Ω`. Every vector `u` of the
point-spectral subspace of `Δ_F` selected by `Ω` with `d₀† u = 0` is `d₁† v` for a vector `v` of
the point-spectral subspace of `Δ_G` selected by `Ω`. -/
theorem exists_mem_pointSpectralSubspace_hodgeLaplacian_mem_graph_adjoint_of_mem_ker
    (hd₀ : Dense (d₀.domain : Set E)) (hc₁ : d₁.IsClosed) (hd₁ : Dense (d₁.domain : Set F))
    (h₀₁ : LinearMap.range d₀.toFun ≤ d₁.ker) (h₁₂ : LinearMap.range d₁.toFun ≤ d₂.ker)
    {Ω : Set ℝ} (hΩ : 0 ∉ Ω) {u : F} (hu : u ∈ (hodgeLaplacian d₀ d₁).pointSpectralSubspace Ω)
    (hu₀ : u ∈ d₀†.ker) :
    ∃ v ∈ (hodgeLaplacian d₁ d₂).pointSpectralSubspace Ω, (v, u) ∈ d₁†.graph := by
  obtain ⟨y, ⟨⟨v, y'⟩, ⟨hvy, hv⟩, rfl⟩, g, hg, rfl⟩ := Submodule.mem_sup.1
    (pointSpectralSubspace_hodgeLaplacian_le_map_adjoint_sup_range_adjoint_adjoint hd₀ hc₁ hd₁
      h₀₁ h₁₂ hΩ hu)
  -- The correction `g` lies in `range d₀†† ⊓ ker d₀†`, which is zero.
  have hgker : g ∈ d₀†.ker := by
    simpa using d₀†.ker.sub_mem hu₀
      (range_adjoint_le_ker_adjoint hd₀ h₀₁ (mem_range_iff.2 ⟨v, hvy⟩))
  have hg0 : g = 0 := Submodule.disjoint_def.1 (disjoint_range_adjoint_ker d₀†) g hg hgker
  exact ⟨v, hv, by simpa [hg0] using hvy⟩

end LinearPMap
