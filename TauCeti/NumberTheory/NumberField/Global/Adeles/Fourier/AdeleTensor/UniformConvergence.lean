/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.AdeleTensor.SchwartzBruhat
public import TauCeti.Topology.Algebra.Module.GeneralLinearGroup
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.LatticeSum
import TauCeti.Topology.Algebra.Module.Equiv.SMul
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Uniform convergence and continuity of lattice sums on adelic vector spaces

Let `K` be a number field with adeles `𝔸 = K_∞ × 𝔸_f`, let `V` be a finite-dimensional `K`-vector
space with `V_𝔸 = 𝔸 ⊗[K] V`, and let `f ∈ S(V_𝔸)` (`adeleTensorSchwartzBruhat`). This file proves
that the lattice sums `∑_{v ∈ V} |f (g (x + 1 ⊗ v))|` converge uniformly for `x` and `g` in
compact sets (`tendstoUniformlyOn_tsum_norm_comp_linearEquiv_add_one_tmul`), and the same for the
transform `f̂` for any nondegenerate `B`
(`tendstoUniformlyOn_tsum_norm_fourierIntegral_comp_linearEquiv_add_one_tmul`).

Mathlib puts no topology on the group `V_𝔸 ≃ₗ[𝔸] V_𝔸`, so `g` runs through a family `G p`
indexed by a topological space `X` such that `p ↦ (G p)⁻¹ y` is continuous for every `y`. This
covers every topology on `GL(V_𝔸)` making `g ↦ g⁻¹ y` continuous (take `X = GL(V_𝔸)` and
`G = id`), for instance `GL_n(𝔸)` acting through a basis, and the ideles acting by scalars
(`tendstoUniformlyOn_tsum_norm_comp_smul_add_one_tmul`). Only the continuity of the inverses
enters, since the bound uses that `x + 1 ⊗ v = g⁻¹ (g (x + 1 ⊗ v))` stays controlled by
`g (x + 1 ⊗ v)`.
It cannot be dropped: over `ℚ`, the adeles `aₙ` equal to `1` except for `pₙ` at the `n`-th prime
tend to `1` in `𝔸`, but `∑_{ξ ∈ ℚ} |f (aₙ ξ)|` for `f = exp (-π x_∞²) ⊗ 1_{∏ ℤ_p}` grows like `pₙ`.

On `GL(V_𝔸) = V_𝔸 ≃ₗ[𝔸] V_𝔸` itself this file uses the topology of
`TauCeti.Topology.Algebra.Module.GeneralLinearGroup`: an automorphism is recorded through itself
and its inverse in the endomorphism algebra with its module topology, so that a family `G` is
continuous exactly when `G` and `G⁻¹` are continuous into the endomorphisms. For this topology
`GL(V_𝔸)` is a locally compact group, the action on `V_𝔸` and its inverse are jointly continuous,
and the lattice sums converge locally uniformly on `GL(V_𝔸) × V_𝔸`
(`tendstoLocallyUniformly_tsum_comp_linearEquiv_add_one_tmul`). Hence
`(g, x) ↦ ∑_{v ∈ V} f (g (x + 1 ⊗ v))` is continuous
(`continuous_tsum_comp_linearEquiv_add_one_tmul`), and so is its composite with continuous families
of automorphisms and points (`Continuous.tsum_comp_linearEquiv_add_one_tmul`), with the ideles
acting by scalars (`continuous_tsum_comp_smul_add_one_tmul`) as a special case.

The proof gives a summable majorant
(`exists_summable_forall_norm_comp_linearEquiv_add_one_tmul_le`). In the coordinates of a
basis, `g` becomes an `𝔸`-linear automorphism `T` of `𝔸^n`, `f` an element of `S(𝔸^n)` and `1 ⊗ v`
the point of `K^n` given by the coordinates of `v`, so the majorant is the one on `𝔸^n` from
`Fourier.SchwartzBruhat.LatticeSum`
(`exists_summable_forall_norm_comp_linearEquiv_add_algebraMap_le`). That argument generalises the
one-idele proof first given in Tau Ceti for `exists_summable_forall_norm_comp_mul_add_algebraMap_le`
on `𝔸_K`, which is now the case `ι = Unit` with ideles acting by scalars.

## Main results

* `TauCeti.GlobalNumberFields.exists_summable_forall_norm_comp_linearEquiv_add_one_tmul_le`:
  a summable majorant for `‖f (g (x + 1 ⊗ v))‖` over `v ∈ V`, uniform on compact sets.
* `TauCeti.GlobalNumberFields.tendstoUniformlyOn_tsum_norm_comp_linearEquiv_add_one_tmul`,
  `TauCeti.GlobalNumberFields.tendstoUniformlyOn_tsum_comp_linearEquiv_add_one_tmul`: uniform
  convergence of `∑_{v ∈ V} |f (g (x + 1 ⊗ v))|` and `∑_{v ∈ V} f (g (x + 1 ⊗ v))` on compact sets.
* `tendstoUniformlyOn_tsum_norm_fourierIntegral_comp_linearEquiv_add_one_tmul` (in
  `TauCeti.GlobalNumberFields`): the same for the transform `f̂`.
* `TauCeti.GlobalNumberFields.tendstoUniformlyOn_tsum_norm_comp_smul_add_one_tmul`: the case of
  ideles acting by scalars.
* `TauCeti.GlobalNumberFields.tendstoLocallyUniformly_tsum_norm_comp_linearEquiv_add_one_tmul`,
  `TauCeti.GlobalNumberFields.tendstoLocallyUniformly_tsum_comp_linearEquiv_add_one_tmul`: locally
  uniform convergence on `GL(V_𝔸) × V_𝔸`.
* `TauCeti.GlobalNumberFields.continuous_tsum_comp_linearEquiv_add_one_tmul`: continuity of
  `(g, x) ↦ ∑_{v ∈ V} f (g (x + 1 ⊗ v))` on `GL(V_𝔸) × V_𝔸`, and
  `continuous_tsum_fourierIntegral_comp_linearEquiv_add_one_tmul` (in
  `TauCeti.GlobalNumberFields`) for `f̂`.
* `Continuous.tsum_comp_linearEquiv_add_one_tmul`: continuity along continuous families.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels
  and A. Fröhlich, eds., *Algebraic Number Theory* (1967), §4.2.
* A. Weil, *Basic Number Theory*, Chapter VII, §2.
-/

public section

noncomputable section

open Function Module NumberField
open scoped NumberField.AdeleRing TensorProduct

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {X : Type*} [TopologicalSpace X]
  {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [TopologicalSpace (𝔸[K] ⊗[K] V)] [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] V)]

/-- **Uniform domination of lattice sums on `V_𝔸`.** Let `G p` be `𝔸`-linear automorphisms of
`V_𝔸`, indexed by a topological space `X`, such that `p ↦ (G p)⁻¹ y` is continuous for every `y`.
For `f ∈ S(V_𝔸)` and a compact set `S` of pairs `(p, x)`, there is a summable `u` on `V` with
`‖f (G p (x + 1 ⊗ v))‖ ≤ u v` for all `v ∈ V` and `(p, x) ∈ S`. -/
theorem exists_summable_forall_norm_comp_linearEquiv_add_one_tmul_le
    (G : X → (𝔸[K] ⊗[K] V) ≃ₗ[𝔸[K]] (𝔸[K] ⊗[K] V)) (hG : ∀ y, Continuous fun p ↦ (G p).symm y)
    {f : 𝔸[K] ⊗[K] V → ℂ} (hf : f ∈ adeleTensorSchwartzBruhat K V)
    {S : Set (X × (𝔸[K] ⊗[K] V))} (hS : IsCompact S) :
    ∃ u : V → ℝ, Summable u ∧ ∀ v : V, ∀ p ∈ S, ‖f (G p.1 (p.2 + 1 ⊗ₜ v))‖ ≤ u v := by
  set b := Module.finBasis K V
  set e := TauCeti.ModuleTopology.equivFunHomeomorph (b.baseChange 𝔸[K])
  let T : X → _ := fun p ↦ (b.baseChange 𝔸[K]).equivFun.symm.trans
    ((G p).trans (b.baseChange 𝔸[K]).equivFun)
  have hT (y : Fin (finrank K V) → 𝔸[K]) : Continuous fun p ↦ (T p).symm y := by
    convert e.continuous.comp (hG (e.symm y)) using 1
    funext p
    simp [T, e]
  obtain ⟨u, hu, hfu⟩ := exists_summable_forall_norm_comp_linearEquiv_add_algebraMap_le T hT
    ((mem_adeleTensorSchwartzBruhat_iff b).1 hf)
    (hS.image (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
  refine ⟨fun v ↦ u (b.equivFun v), hu.comp_injective b.equivFun.injective, fun v p hp ↦ ?_⟩
  convert hfu (b.equivFun v) (p.1, e p.2) ⟨p, hp, rfl⟩ using 2
  rw [← funext (b.baseChange_equivFun_one_tmul v)]
  simp only [T, e, comp_apply, TauCeti.ModuleTopology.equivFunHomeomorph_apply]
  rw [← map_add, LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]

/-- **Uniform convergence of lattice sums on `V_𝔸`.** For `f ∈ S(V_𝔸)` the series
`∑_{v ∈ V} |f (g (x + 1 ⊗ v))|` converges uniformly for `(g, x)` in a compact set, where `g = G p`
runs through `𝔸`-linear automorphisms of `V_𝔸` such that `p ↦ g⁻¹ y` is continuous for every
`y`. -/
theorem tendstoUniformlyOn_tsum_norm_comp_linearEquiv_add_one_tmul
    (G : X → (𝔸[K] ⊗[K] V) ≃ₗ[𝔸[K]] (𝔸[K] ⊗[K] V)) (hG : ∀ y, Continuous fun p ↦ (G p).symm y)
    {f : 𝔸[K] ⊗[K] V → ℂ} (hf : f ∈ adeleTensorSchwartzBruhat K V)
    {S : Set (X × (𝔸[K] ⊗[K] V))} (hS : IsCompact S) :
    TendstoUniformlyOn (fun s p ↦ ∑ v ∈ s, ‖f (G p.1 (p.2 + 1 ⊗ₜ v))‖)
      (fun p ↦ ∑' v : V, ‖f (G p.1 (p.2 + 1 ⊗ₜ v))‖) Filter.atTop S := by
  obtain ⟨u, hu, hfu⟩ := exists_summable_forall_norm_comp_linearEquiv_add_one_tmul_le G hG hf hS
  exact tendstoUniformlyOn_tsum hu fun v p hp ↦ (norm_norm _).trans_le (hfu v p hp)

/-- For `f ∈ S(V_𝔸)` the series `∑_{v ∈ V} f (g (x + 1 ⊗ v))` converges uniformly for `(g, x)` in a
compact set, where `g = G p` runs through `𝔸`-linear automorphisms of `V_𝔸` such that
`p ↦ g⁻¹ y` is continuous for every `y`. -/
theorem tendstoUniformlyOn_tsum_comp_linearEquiv_add_one_tmul
    (G : X → (𝔸[K] ⊗[K] V) ≃ₗ[𝔸[K]] (𝔸[K] ⊗[K] V)) (hG : ∀ y, Continuous fun p ↦ (G p).symm y)
    {f : 𝔸[K] ⊗[K] V → ℂ} (hf : f ∈ adeleTensorSchwartzBruhat K V)
    {S : Set (X × (𝔸[K] ⊗[K] V))} (hS : IsCompact S) :
    TendstoUniformlyOn (fun s p ↦ ∑ v ∈ s, f (G p.1 (p.2 + 1 ⊗ₜ v)))
      (fun p ↦ ∑' v : V, f (G p.1 (p.2 + 1 ⊗ₜ v))) Filter.atTop S := by
  obtain ⟨u, hu, hfu⟩ := exists_summable_forall_norm_comp_linearEquiv_add_one_tmul_le G hG hf hS
  exact tendstoUniformlyOn_tsum hu hfu

/-- **Uniform convergence of lattice sums on `V_𝔸` for ideles acting by scalars.** For
`f ∈ S(V_𝔸)` the series `∑_{v ∈ V} |f (a (x + 1 ⊗ v))|` converges uniformly for `(a, x)` in a
compact set of pairs of an idele and a point of `V_𝔸`. -/
theorem tendstoUniformlyOn_tsum_norm_comp_smul_add_one_tmul {f : 𝔸[K] ⊗[K] V → ℂ}
    (hf : f ∈ adeleTensorSchwartzBruhat K V) {S : Set (IdeleGroup (𝓞 K) K × (𝔸[K] ⊗[K] V))}
    (hS : IsCompact S) :
    TendstoUniformlyOn (fun s p ↦ ∑ v ∈ s, ‖f ((p.1 : 𝔸[K]) • (p.2 + 1 ⊗ₜ v))‖)
      (fun p ↦ ∑' v : V, ‖f ((p.1 : 𝔸[K]) • (p.2 + 1 ⊗ₜ v))‖) Filter.atTop S := by
  simpa only [LinearEquiv.smulOfUnit_apply] using
    tendstoUniformlyOn_tsum_norm_comp_linearEquiv_add_one_tmul (fun a ↦ LinearEquiv.smulOfUnit a)
      LinearEquiv.continuous_smulOfUnit_symm_apply hf hS

/-! ### Continuity on `GL(V_𝔸) × V_𝔸` -/

/-- **Locally uniform convergence of lattice sums on `GL(V_𝔸) × V_𝔸`.** For `f ∈ S(V_𝔸)` the
series `∑_{v ∈ V} |f (g (x + 1 ⊗ v))|` converges locally uniformly in `(g, x)`, where the
`𝔸`-linear automorphisms `g` of `V_𝔸` carry the topology of `g` and `g⁻¹` as endomorphisms. -/
theorem tendstoLocallyUniformly_tsum_norm_comp_linearEquiv_add_one_tmul {f : 𝔸[K] ⊗[K] V → ℂ}
    (hf : f ∈ adeleTensorSchwartzBruhat K V) :
    TendstoLocallyUniformly
      (fun s (p : ((𝔸[K] ⊗[K] V) ≃ₗ[𝔸[K]] (𝔸[K] ⊗[K] V)) × (𝔸[K] ⊗[K] V)) ↦
        ∑ v ∈ s, ‖f (p.1 (p.2 + 1 ⊗ₜ v))‖)
      (fun p ↦ ∑' v : V, ‖f (p.1 (p.2 + 1 ⊗ₜ v))‖) Filter.atTop :=
  tendstoLocallyUniformly_iff_forall_isCompact.2 fun _ hS ↦
    tendstoUniformlyOn_tsum_norm_comp_linearEquiv_add_one_tmul (fun g ↦ g)
      (fun _ ↦ continuous_linearEquiv_symm_apply.comp (continuous_id.prodMk continuous_const)) hf hS

/-- For `f ∈ S(V_𝔸)` the series `∑_{v ∈ V} f (g (x + 1 ⊗ v))` converges locally uniformly in
`(g, x) ∈ GL(V_𝔸) × V_𝔸`, where `g` carries the topology of `g` and `g⁻¹` as endomorphisms. -/
theorem tendstoLocallyUniformly_tsum_comp_linearEquiv_add_one_tmul {f : 𝔸[K] ⊗[K] V → ℂ}
    (hf : f ∈ adeleTensorSchwartzBruhat K V) :
    TendstoLocallyUniformly
      (fun s (p : ((𝔸[K] ⊗[K] V) ≃ₗ[𝔸[K]] (𝔸[K] ⊗[K] V)) × (𝔸[K] ⊗[K] V)) ↦
        ∑ v ∈ s, f (p.1 (p.2 + 1 ⊗ₜ v)))
      (fun p ↦ ∑' v : V, f (p.1 (p.2 + 1 ⊗ₜ v))) Filter.atTop :=
  tendstoLocallyUniformly_iff_forall_isCompact.2 fun _ hS ↦
    tendstoUniformlyOn_tsum_comp_linearEquiv_add_one_tmul (fun g ↦ g)
      (fun _ ↦ continuous_linearEquiv_symm_apply.comp (continuous_id.prodMk continuous_const)) hf hS

/-- **Continuity of lattice sums on `GL(V_𝔸) × V_𝔸`.** For `f ∈ S(V_𝔸)` the function
`(g, x) ↦ ∑_{v ∈ V} f (g (x + 1 ⊗ v))` is continuous, where the `𝔸`-linear automorphisms `g` of
`V_𝔸` carry the topology of `g` and `g⁻¹` as endomorphisms. -/
theorem continuous_tsum_comp_linearEquiv_add_one_tmul {f : 𝔸[K] ⊗[K] V → ℂ}
    (hf : f ∈ adeleTensorSchwartzBruhat K V) :
    Continuous fun p : ((𝔸[K] ⊗[K] V) ≃ₗ[𝔸[K]] (𝔸[K] ⊗[K] V)) × (𝔸[K] ⊗[K] V) ↦
      ∑' v : V, f (p.1 (p.2 + 1 ⊗ₜ v)) :=
  (tendstoLocallyUniformly_tsum_comp_linearEquiv_add_one_tmul hf).continuous <|
    Filter.Frequently.of_forall fun s ↦ continuous_finsetSum s fun _ _ ↦
      (continuous_of_mem_adeleTensorSchwartzBruhat hf).comp <| continuous_linearEquiv_apply.comp <|
        continuous_fst.prodMk (continuous_snd.add continuous_const)

/-- **Continuity of lattice sums along continuous families.** For `f ∈ S(V_𝔸)`, a continuous family
`G` of `𝔸`-linear automorphisms of `V_𝔸` (equivalently, `p ↦ G p` and `p ↦ (G p)⁻¹` are continuous
into the endomorphisms, `TauCeti.continuous_linearEquiv_iff`) and a continuous family `x` of
points of `V_𝔸`, the function `p ↦ ∑_{v ∈ V} f (G p (x p + 1 ⊗ v))` is continuous. -/
theorem _root_.Continuous.tsum_comp_linearEquiv_add_one_tmul
    {G : X → (𝔸[K] ⊗[K] V) ≃ₗ[𝔸[K]] (𝔸[K] ⊗[K] V)} (hG : Continuous G)
    {x : X → 𝔸[K] ⊗[K] V} (hx : Continuous x) {f : 𝔸[K] ⊗[K] V → ℂ}
    (hf : f ∈ adeleTensorSchwartzBruhat K V) :
    Continuous fun p ↦ ∑' v : V, f (G p (x p + 1 ⊗ₜ v)) :=
  (continuous_tsum_comp_linearEquiv_add_one_tmul hf).comp (hG.prodMk hx)

/-- **Continuity of lattice sums for ideles acting by scalars.** For `f ∈ S(V_𝔸)` the function
`(a, x) ↦ ∑_{v ∈ V} f (a (x + 1 ⊗ v))` of an idele and a point of `V_𝔸` is continuous. -/
theorem continuous_tsum_comp_smul_add_one_tmul {f : 𝔸[K] ⊗[K] V → ℂ}
    (hf : f ∈ adeleTensorSchwartzBruhat K V) :
    Continuous fun p : IdeleGroup (𝓞 K) K × (𝔸[K] ⊗[K] V) ↦
      ∑' v : V, f ((p.1 : 𝔸[K]) • (p.2 + 1 ⊗ₜ v)) := by
  simpa only [Function.comp_apply, LinearEquiv.smulOfUnit_apply] using
    ((continuous_linearEquiv_smulOfUnit (V := 𝔸[K] ⊗[K] V)).comp
      continuous_fst).tsum_comp_linearEquiv_add_one_tmul continuous_snd hf

variable [MeasurableSpace (𝔸[K] ⊗[K] V)] [BorelSpace (𝔸[K] ⊗[K] V)] in
/-- **Continuity of lattice sums of the transform on `GL(V_𝔸) × V_𝔸`.** For a nondegenerate
bilinear form `B` on `V` and `f ∈ S(V_𝔸)`, the function `(g, x) ↦ ∑_{v ∈ V} f̂ (g (x + 1 ⊗ v))` of
the transform `f̂` for `ψ (B_𝔸 (·, ·))` and the self-dual measure is continuous, where `g` carries
the topology of `g` and `g⁻¹` as endomorphisms. -/
theorem continuous_tsum_fourierIntegral_comp_linearEquiv_add_one_tmul
    {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate) {f : 𝔸[K] ⊗[K] V → ℂ}
    (hf : f ∈ adeleTensorSchwartzBruhat K V) :
    Continuous fun p : ((𝔸[K] ⊗[K] V) ≃ₗ[𝔸[K]] (𝔸[K] ⊗[K] V)) × (𝔸[K] ⊗[K] V) ↦
      ∑' v : V, VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
        (B.baseChange 𝔸[K]) f (p.1 (p.2 + 1 ⊗ₜ v)) :=
  continuous_tsum_comp_linearEquiv_add_one_tmul
    (fourierIntegral_mem_adeleTensorSchwartzBruhat hB hf)


variable [MeasurableSpace (𝔸[K] ⊗[K] V)] [BorelSpace (𝔸[K] ⊗[K] V)]

/-- **Uniform convergence of lattice sums of the transform on `V_𝔸`.** For a nondegenerate
bilinear form `B` on `V` and `f ∈ S(V_𝔸)`, the series `∑_{v ∈ V} |f̂ (g (x + 1 ⊗ v))|` of the
transform `f̂` for `ψ (B_𝔸 (·, ·))` and the self-dual measure converges uniformly for `(g, x)` in a
compact set, where `g = G p` runs through `𝔸`-linear automorphisms of `V_𝔸` such that
`p ↦ g⁻¹ y` is continuous for every `y`. -/
theorem tendstoUniformlyOn_tsum_norm_fourierIntegral_comp_linearEquiv_add_one_tmul
    {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate)
    (G : X → (𝔸[K] ⊗[K] V) ≃ₗ[𝔸[K]] (𝔸[K] ⊗[K] V)) (hG : ∀ y, Continuous fun p ↦ (G p).symm y)
    {f : 𝔸[K] ⊗[K] V → ℂ} (hf : f ∈ adeleTensorSchwartzBruhat K V)
    {S : Set (X × (𝔸[K] ⊗[K] V))} (hS : IsCompact S) :
    TendstoUniformlyOn (fun s p ↦ ∑ v ∈ s, ‖VectorFourier.fourierIntegral (adeleAddChar K)
        (adeleTensorSelfDualHaar K V) (B.baseChange 𝔸[K]) f (G p.1 (p.2 + 1 ⊗ₜ v))‖)
      (fun p ↦ ∑' v : V, ‖VectorFourier.fourierIntegral (adeleAddChar K)
        (adeleTensorSelfDualHaar K V) (B.baseChange 𝔸[K]) f (G p.1 (p.2 + 1 ⊗ₜ v))‖)
      Filter.atTop S :=
  tendstoUniformlyOn_tsum_norm_comp_linearEquiv_add_one_tmul G hG
    (fourierIntegral_mem_adeleTensorSchwartzBruhat hB hf) hS

end TauCeti.GlobalNumberFields
