/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.MinimalArea
public import TauCeti.Topology.ContinuousMap.UnparametrizedMap
import Mathlib.Topology.Compactness.CountablyCompact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Geometry.Manifold.SmoothEmbedding.Euclidean
import TauCeti.Geometry.Symplectic.Manifold.Energy.Sphere
import TauCeti.Geometry.Symplectic.Manifold.Sphere.ProductCurve
import TauCeti.Topology.Compactification.OnePoint.SecondCountable

/-!
# Moduli spaces of pseudoholomorphic spheres of a given area and their compactness

Let `ω` be a closed two-form on a closed manifold `M` and `J` an almost complex structure on `M`.
The Möbius group `PSL(2, ℂ)` acts by reparametrization on the nonconstant `J`-holomorphic spheres
`u : OnePoint ℂ → M`, and preserves their area, the integral of `ω` over the class of `u`. This file
defines the moduli spaces of unparametrized `J`-holomorphic spheres of area `a`
(`TauCeti.SmoothTwoForm.areaSphereModuli`) and of such spheres with one marked point
(`TauCeti.SmoothTwoForm.areaMarkedSphereModuli`), as subsets of the orbit spaces
`TauCeti.UnparametrizedMap` and `TauCeti.MarkedUnparametrizedMap` of continuous spheres, with the
quotient of the topology of uniform convergence.

These spaces are not compact in general, because spheres can bubble. If `ω` tames `J` and `a` is
at most the area of every nonconstant `J`-holomorphic sphere, they are compact
(`TauCeti.SmoothTwoForm.isCompact_areaMarkedSphereModuli`). The same holds in families: let the
structures `J p` be `C²` jointly in the point of `M` and a parameter `p` in an open subset `U` of a
finite-dimensional space, and let `K ⊆ U` be compact. If `ω` tames `J p` and `a` is at most the area
of every nonconstant `J p`-holomorphic sphere for all `p ∈ K`, then the space of pairs of `p ∈ K`
and a `J p`-holomorphic sphere of area `a` is compact
(`TauCeti.SmoothTwoForm.isCompact_setOf_mem_areaMarkedSphereModuli`). This follows from
`TauCeti.SmoothTwoForm.exists_strictMono_tendsto_comp_smul_of_forall_le_sphereIntegral`: the orbit
spaces are second countable, so sequences suffice.

## Main definitions

* `TauCeti.SmoothTwoForm.areaMarkedSphereModuli`, `TauCeti.SmoothTwoForm.areaSphereModuli`: the
  one-marked and the unmarked moduli space of `J`-holomorphic spheres of area `a`.

## Main results

* `TauCeti.SmoothTwoForm.mk_mem_areaMarkedSphereModuli_iff`,
  `TauCeti.SmoothTwoForm.mk_mem_areaSphereModuli_iff`: membership is a condition on any
  representative.
* `TauCeti.SmoothTwoForm.forget_mem_areaSphereModuli_iff`: the one-marked moduli space is the full
  preimage of the unmarked one under forgetting the marked point.
* `TauCeti.SmoothTwoForm.exists_strictMono_tendsto_mem_areaMarkedSphereModuli`: sequential
  compactness, for a convergent sequence of structures.
* `TauCeti.SmoothTwoForm.isCompact_setOf_mem_areaMarkedSphereModuli`,
  `TauCeti.SmoothTwoForm.isCompact_setOf_mem_areaSphereModuli`: compactness over a compact family.
* `TauCeti.SmoothTwoForm.isCompact_areaMarkedSphereModuli`,
  `TauCeti.SmoothTwoForm.isCompact_areaSphereModuli`: compactness for one structure.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Inventiones Mathematicae 82
  (1985), 307–347, §1.5.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications 52, 2012, Sections 4.6–4.7 and 9.3.
-/

public section

noncomputable section

open Filter Function OnePoint Set Topology
open scoped Manifold MatrixGroups TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm

attribute [local instance] Complex.finrank_real_complex_fact

variable {E G M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [T2Space M] {ω : SmoothTwoForm I M}
  {J : SmoothAlmostComplexStructure I M} {a : ℝ}

/-! ### The moduli spaces -/

/-- **The one-marked moduli space of pseudoholomorphic spheres of area `a`.** For a two-form `ω` and
an almost complex structure `J` on `M`, the one-marked unparametrized spheres `[u, z]` represented
by a nonconstant smooth `J`-holomorphic sphere `u : OnePoint ℂ → M` over whose class the integral of
`ω` is `a`. -/
def areaMarkedSphereModuli (ω : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M) (a : ℝ) :
    Set (MarkedUnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) M) :=
  {x | ∃ (u : NonconstantMap (OnePoint ℂ) M) (z : OnePoint ℂ),
    Quotient.mk _ (u, z) = x ∧ ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) u ∧
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J u ∧
      sphereIntegral ω.val (u ∞)
        (HomotopyGroup.map u.toContinuousMap rfl ⟦riemannSphereSquare⟧) = a}

/-- **The moduli space of unparametrized pseudoholomorphic spheres of area `a`**, represented by the
nonconstant smooth `J`-holomorphic spheres `u : OnePoint ℂ → M` over whose class the integral of the
two-form `ω` is `a`. -/
def areaSphereModuli (ω : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M) (a : ℝ) :
    Set (UnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) M) :=
  {x | ∃ u : NonconstantMap (OnePoint ℂ) M, Quotient.mk _ u = x ∧ ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) u ∧
    IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J u ∧
    sphereIntegral ω.val (u ∞)
      (HomotopyGroup.map u.toContinuousMap rfl ⟦riemannSphereSquare⟧) = a}

/-- **Membership in the one-marked moduli space is a condition on any representative.** For a closed
form `ω`, the class of a marked sphere `(u, z)` lies in `ω.areaMarkedSphereModuli J a` exactly when
`u` itself is smooth, `J`-holomorphic and of area `a`. -/
theorem mk_mem_areaMarkedSphereModuli_iff (hω : ω.IsClosed) {u : NonconstantMap (OnePoint ℂ) M}
    {z : OnePoint ℂ} :
    Quotient.mk _ (u, z) ∈ ω.areaMarkedSphereModuli J a ↔ ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) u ∧
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J u ∧
      sphereIntegral ω.val (u ∞)
        (HomotopyGroup.map u.toContinuousMap rfl ⟦riemannSphereSquare⟧) = a := by
  refine ⟨?_, fun h ↦ ⟨u, z, rfl, h⟩⟩
  rintro ⟨v, w, hvw, hv, hhol, ha⟩
  obtain ⟨⟨u, hu⟩, hnc⟩ := u
  obtain ⟨g, rfl⟩ : ∃ g : PSL(2, ℂ), u = v ∘ (g • ·) :=
    MarkedUnparametrizedMap.exists_coe_eq_comp_smul_of_mk_eq_mk hvw
  exact ⟨hv.comp (contMDiff_const_smul g), hhol.comp_smul g,
    (sphereIntegral_comp_smul hω hv g).trans ha⟩

/-- **The one-marked moduli space is the full preimage of the unmarked one.** A one-marked
unparametrized sphere lies in `ω.areaMarkedSphereModuli J a` exactly when the unparametrized sphere
obtained by forgetting its marked point lies in `ω.areaSphereModuli J a`. -/
@[simp]
theorem forget_mem_areaSphereModuli_iff
    {x : MarkedUnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) M} :
    MarkedUnparametrizedMap.forget x ∈ ω.areaSphereModuli J a ↔
      x ∈ ω.areaMarkedSphereModuli J a := by
  induction x using Quotient.inductionOn with | h x =>
  obtain ⟨v, z⟩ := x
  rw [MarkedUnparametrizedMap.forget_mk]
  constructor
  · rintro ⟨u, hu, h⟩
    obtain ⟨g, hg⟩ : u ∈ MulAction.orbit PSL(2, ℂ) v := Quotient.exact hu
    exact ⟨u, g • z, Quotient.sound ⟨g, Prod.ext hg rfl⟩, h⟩
  · rintro ⟨u, w, huw, h⟩
    refine ⟨u, ?_, h⟩
    rw [← MarkedUnparametrizedMap.forget_mk u w, huw, MarkedUnparametrizedMap.forget_mk]

/-- Forgetting the marked point carries the one-marked moduli space onto the unmarked one. -/
@[simp]
theorem image_forget_areaMarkedSphereModuli :
    MarkedUnparametrizedMap.forget '' ω.areaMarkedSphereModuli J a = ω.areaSphereModuli J a := by
  rw [← image_preimage_eq (ω.areaSphereModuli J a) MarkedUnparametrizedMap.forget_surjective]
  exact congrArg _ (ext fun _ ↦ forget_mem_areaSphereModuli_iff.symm)

/-- **Membership in the moduli space is a condition on any representative.** For a closed form `ω`,
the class of a nonconstant sphere `u` lies in `ω.areaSphereModuli J a` exactly when `u` itself is
smooth, `J`-holomorphic and of area `a`. -/
theorem mk_mem_areaSphereModuli_iff (hω : ω.IsClosed) {u : NonconstantMap (OnePoint ℂ) M} :
    Quotient.mk _ u ∈ ω.areaSphereModuli J a ↔ ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) u ∧
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J u ∧
      sphereIntegral ω.val (u ∞)
        (HomotopyGroup.map u.toContinuousMap rfl ⟦riemannSphereSquare⟧) = a := by
  refine ⟨?_, fun h ↦ ⟨u, rfl, h⟩⟩
  rintro ⟨v, hvu, h⟩
  obtain ⟨g, hg⟩ : v ∈ MulAction.orbit PSL(2, ℂ) u := Quotient.exact hvu
  refine (mk_mem_areaMarkedSphereModuli_iff hω (z := ∞)).1 ⟨v, g • ∞, ?_, h⟩
  exact Quotient.sound ⟨g, Prod.ext hg rfl⟩

/-! ### Compactness -/

section Compactness

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {J : P → SmoothAlmostComplexStructure I M} {U K : Set P}

/-- **Sequential compactness of the one-marked moduli spaces of minimal area.** Let `J p` be almost
complex structures on a closed manifold `M`, `C²` jointly in the point of `M` and a parameter `p`
in an open subset `U` of a finite-dimensional space, let `p n → p₀ ∈ U`, and let the closed
two-form `ω` tame every `J (p n)` and `J p₀`. If every nonconstant `J p₀`-holomorphic sphere has
area at least `a`, then marked `J (p n)`-holomorphic spheres of area `a` have a subsequence
converging in the space of one-marked unparametrized maps to a marked `J p₀`-holomorphic sphere of
area `a`. -/
theorem exists_strictMono_tendsto_mem_areaMarkedSphereModuli (hω : ω.IsClosed) (hU : IsOpen U)
    (hJ : ∀ α : M, ContDiffOn ℝ 2 (fun q : P × E ↦ (J q.1).inChart α q.2)
      (U ×ˢ (extChartAt I α).target)) {p : ℕ → P} {p₀ : P} (hp : Tendsto p atTop (𝓝 p₀))
    (hp₀ : p₀ ∈ U) (hJt : ∀ n, ω.Tames (J (p n))) (hJt₀ : ω.Tames (J p₀))
    (hmin : ∀ (v : OnePoint ℂ → M) (hv : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) v),
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (J p₀) v → (¬ ∀ z z', v z = v z') → a ≤ sphereIntegral ω.val (v ∞)
          (HomotopyGroup.map ⟨v, hv.continuous⟩ rfl ⟦riemannSphereSquare⟧))
    {x : ℕ → MarkedUnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) M}
    (hx : ∀ n, x n ∈ ω.areaMarkedSphereModuli (J (p n)) a) :
    ∃ (φ : ℕ → ℕ) (y : MarkedUnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) M), StrictMono φ ∧
      Tendsto (x ∘ φ) atTop (𝓝 y) ∧ y ∈ ω.areaMarkedSphereModuli (J p₀) a := by
  choose u z hxu hu hhol hua using hx
  -- The area `a` is positive, since it is that of the nonconstant sphere `u 0`.
  have ha : 0 < a := by
    obtain ⟨y, y', hy⟩ := (u 0).exists_apply_ne
    rw [← hua 0]
    exact ((hJt 0).sphereIntegral_nonneg hω (hu 0) (hhol 0)).lt_of_ne fun h ↦
      hy (((hJt 0).sphereIntegral_eq_zero_iff hω (hu 0) (hhol 0)).1 h.symm y y')
  obtain ⟨φ, g, v, hφ, hconv, hv, hvh, hva⟩ :=
    exists_strictMono_tendsto_comp_smul_of_forall_le_sphereIntegral hω hU hJ hp hp₀ hJt hJt₀ ha
      hmin (u := fun n ↦ (u n).toContinuousMap) hu hhol
      (tendsto_const_nhds.congr fun n ↦ (hua n).symm)
  -- The limit is not constant, since its area `a` is positive.
  have hnc : ∃ z w, v z ≠ v w := by
    by_contra! h
    exact ha.ne (hva.symm.trans ((hJt₀.sphereIntegral_eq_zero_iff hω hv hvh).2 h)).symm
  -- The marked points, moved along with the reparametrizations, subconverge too.
  obtain ⟨z₀, -, ψ, hψ, hz⟩ :=
    isCompact_univ.tendsto_subseq fun n ↦ mem_univ ((g n)⁻¹ • z (φ n))
  refine ⟨φ ∘ ψ, Quotient.mk _ (⟨v, hnc⟩, z₀), hφ.comp hψ, ?_, ⟨_, _, rfl, hv, hvh, hva⟩⟩
  have hgu : Tendsto (fun n ↦ (g n)⁻¹ • u (φ n)) atTop (𝓝 ⟨v, hnc⟩) := by
    rw [NonconstantMap.isEmbedding_toContinuousMap.tendsto_nhds_iff]
    refine hconv.congr fun n ↦ ContinuousMap.ext fun y ↦ ?_
    simp only [Function.comp_apply, NonconstantMap.toContinuousMap_smul, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, inv_inv]
  refine ((continuous_quotient_mk'.tendsto _).comp
    ((hgu.comp hψ.tendsto_atTop).prodMk_nhds hz)).congr fun n ↦ ?_
  refine Eq.trans (Quotient.sound ?_) (hxu (φ (ψ n)))
  exact ⟨(g (ψ n))⁻¹, rfl⟩

/-- **Compactness of the one-marked moduli spaces of minimal area over a compact family.** Let
`J p` be almost complex structures on a closed manifold `M`, `C²` jointly in the point of `M` and a
parameter `p` in an open subset `U` of a finite-dimensional space, and let `K ⊆ U` be compact. If
the closed two-form `ω` tames `J p` for `p ∈ K` and every nonconstant `J p`-holomorphic sphere has
area at least `a`, then the space of pairs of `p ∈ K` and a one-marked unparametrized
`J p`-holomorphic sphere of area `a` is compact. -/
theorem isCompact_setOf_mem_areaMarkedSphereModuli (hω : ω.IsClosed) (hU : IsOpen U)
    (hJ : ∀ α : M, ContDiffOn ℝ 2 (fun q : P × E ↦ (J q.1).inChart α q.2)
      (U ×ˢ (extChartAt I α).target)) (hK : IsCompact K) (hKU : K ⊆ U)
    (hJt : ∀ p ∈ K, ω.Tames (J p))
    (hmin : ∀ p ∈ K, ∀ (v : OnePoint ℂ → M) (hv : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) v),
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (J p) v → (¬ ∀ z z', v z = v z') → a ≤ sphereIntegral ω.val (v ∞)
          (HomotopyGroup.map ⟨v, hv.continuous⟩ rfl ⟦riemannSphereSquare⟧)) :
    IsCompact {q : P × MarkedUnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) M |
      q.1 ∈ K ∧ q.2 ∈ ω.areaMarkedSphereModuli (J q.1) a} := by
  -- The orbit space is second countable, so sequential compactness suffices.
  obtain ⟨k, ⟨e⟩⟩ := SmoothEmbedding.exists_nonempty_euclidean_of_compact (I := I) (M := M)
  have := e.isEmbedding.secondCountableTopology
  have := (NonconstantMap.isEmbedding_toContinuousMap
    (Y := OnePoint ℂ) (X := M)).secondCountableTopology
  have := ContinuousConstSMul.secondCountableTopology (Γ := PSL(2, ℂ))
    (T := NonconstantMap (OnePoint ℂ) M × OnePoint ℂ)
  have := FiniteDimensional.proper_real P
  refine (IsSeqCompact.isCountablyCompact fun q hq ↦ ?_).isCompact
  obtain ⟨p₀, hp₀, φ, hφ, hp⟩ := hK.tendsto_subseq fun n ↦ (hq n).1
  obtain ⟨ψ, y, hψ, hy, hym⟩ := exists_strictMono_tendsto_mem_areaMarkedSphereModuli hω hU hJ hp
    (hKU hp₀) (fun n ↦ hJt _ (hq (φ n)).1) (hJt _ hp₀) (hmin _ hp₀) fun n ↦ (hq (φ n)).2
  exact ⟨(p₀, y), ⟨hp₀, hym⟩, φ ∘ ψ, hφ.comp hψ, (hp.comp hψ.tendsto_atTop).prodMk_nhds hy⟩

/-- **Compactness of the moduli spaces of minimal area over a compact family.** Under the hypotheses
of `TauCeti.SmoothTwoForm.isCompact_setOf_mem_areaMarkedSphereModuli`, the space of pairs of `p ∈ K`
and an unparametrized `J p`-holomorphic sphere of area `a` is compact. -/
theorem isCompact_setOf_mem_areaSphereModuli (hω : ω.IsClosed) (hU : IsOpen U)
    (hJ : ∀ α : M, ContDiffOn ℝ 2 (fun q : P × E ↦ (J q.1).inChart α q.2)
      (U ×ˢ (extChartAt I α).target)) (hK : IsCompact K) (hKU : K ⊆ U)
    (hJt : ∀ p ∈ K, ω.Tames (J p))
    (hmin : ∀ p ∈ K, ∀ (v : OnePoint ℂ → M) (hv : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) v),
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (J p) v → (¬ ∀ z z', v z = v z') → a ≤ sphereIntegral ω.val (v ∞)
          (HomotopyGroup.map ⟨v, hv.continuous⟩ rfl ⟦riemannSphereSquare⟧)) :
    IsCompact {q : P × UnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) M |
      q.1 ∈ K ∧ q.2 ∈ ω.areaSphereModuli (J q.1) a} := by
  convert (isCompact_setOf_mem_areaMarkedSphereModuli hω hU hJ hK hKU hJt hmin).image
    (continuous_id.prodMap MarkedUnparametrizedMap.continuous_forget) using 1
  ext ⟨p, x⟩
  constructor
  · rintro ⟨hp, hx⟩
    obtain ⟨y, hy, rfl⟩ := image_forget_areaMarkedSphereModuli.symm.subset hx
    exact ⟨(p, y), ⟨hp, hy⟩, rfl⟩
  · rintro ⟨⟨p, y⟩, ⟨hp, hy⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact ⟨hp, image_forget_areaMarkedSphereModuli.subset (mem_image_of_mem _ hy)⟩

end Compactness

/-- **Compactness of the one-marked moduli space of minimal area.** If the closed two-form `ω` on a
closed manifold tames `J` and every nonconstant `J`-holomorphic sphere has area at least `a`, then
the space of one-marked unparametrized `J`-holomorphic spheres of area `a` is compact. -/
theorem isCompact_areaMarkedSphereModuli (hω : ω.IsClosed) (hJ : ω.Tames J)
    (hmin : ∀ (v : OnePoint ℂ → M) (hv : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) v),
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J v →
        (¬ ∀ z z', v z = v z') → a ≤ sphereIntegral ω.val (v ∞)
          (HomotopyGroup.map ⟨v, hv.continuous⟩ rfl ⟦riemannSphereSquare⟧)) :
    IsCompact (ω.areaMarkedSphereModuli J a) := by
  convert (isCompact_setOf_mem_areaMarkedSphereModuli (P := ℝ) (J := fun _ ↦ J) (K := {0}) hω
    isOpen_univ (fun α ↦ ((J.contDiffOn_inChart α).of_le (by simp)).comp contDiff_snd.contDiffOn
      fun _ h ↦ h.2) isCompact_singleton (subset_univ _) (fun _ _ ↦ hJ)
    fun _ _ ↦ hmin).image continuous_snd using 1
  ext x
  simp

/-- **Compactness of the moduli space of minimal area.** If the closed two-form `ω` on a closed
manifold tames `J` and every nonconstant `J`-holomorphic sphere has area at least `a`, then the
space of unparametrized `J`-holomorphic spheres of area `a` is compact. -/
theorem isCompact_areaSphereModuli (hω : ω.IsClosed) (hJ : ω.Tames J)
    (hmin : ∀ (v : OnePoint ℂ → M) (hv : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) v),
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J v →
        (¬ ∀ z z', v z = v z') → a ≤ sphereIntegral ω.val (v ∞)
          (HomotopyGroup.map ⟨v, hv.continuous⟩ rfl ⟦riemannSphereSquare⟧)) :
    IsCompact (ω.areaSphereModuli J a) := by
  rw [← image_forget_areaMarkedSphereModuli]
  exact (isCompact_areaMarkedSphereModuli hω hJ hmin).image
    MarkedUnparametrizedMap.continuous_forget

end TauCeti.SmoothTwoForm
