/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder.Cylinder
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Vertical.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Vertical.Pullback
import TauCeti.Analysis.Matrix.GeneralLinearGroup.Connected
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ComplexTangentBundle
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chern
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Polar
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.UnitaryFrame
import TauCeti.Geometry.Symplectic.WittExtension
import TauCeti.Topology.VectorBundle.Complex.RectangleTrans

/-!
# The Conley–Zehnder index through two seamed cylinders and the torus they sweep

Let `φ` be a diffeomorphism of a manifold `M` preserving a nondegenerate two-form `σ`, and let
`Y_φ = (ℝ × M) / ((t, x) ∼ (t + 1, φ⁻¹ x))` be its mapping torus, with projection `p` to the circle
and vertical tangent bundle `V = ker dp`, a symplectic vector bundle for the fiber form `σ_v`. The
Floer theory of `φ` is built on `φ⁻¹`-seamed paths, `γ 1 = φ⁻¹ (γ 0)`, whose seam map is
`D = dφ⁻¹`. A seamed path `γ`, such as a seamed orbit, is graded through a smooth `φ⁻¹`-seamed
cylinder `u` from `γ` to a reference path `γ₀` with a seamed reference frame `φ₀`
(`TauCeti.IsSmoothSeamedCylinder.conleyZehnderIndex`). Two such cylinders `u` and `u'` glue, `u` run
backwards followed by `u'`, into a loop of seamed paths, which sweeps the torus

`w (s, t) = [t, rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' (s, t)]`

in the mapping torus. This file proves the **cylinder-change law for seamed cylinders**
(`TauCeti.IsSmoothSeamedCylinder.conleyZehnderIndex_eq_sub_two_mul_verticalTorusChernNumber`):

`CZ(Φ; u') = CZ(Φ; u) - 2 c₁(V)[w]`,

where `c₁(V)[w]` is the first Chern number of `(V, σ_v)` on `w`
(`TauCeti.SmoothMappingTorus.verticalTorusChernNumber`). This is the Chern part of the recapping
law of the grading on the covers of a space of seamed paths: the swept torus is not a torus in `M`,
and its Chern number need not vanish when `c₁` vanishes on the spheres and tori of `M`. It is the
analogue of the cylinder-change law for cylinders between loops
(`TauCeti.IsSmoothCylinder.conleyZehnderIndex_eq_sub_two_mul_torusClutchingNumber`), and its area
counterpart is the recapping law of the action
(`TauCeti.Floer.IsSmoothReferenceCylinder.areaTransgression_seamedTorusClassHom`).

The proof extends frames over the cylinders, with complex structures on `V` in place of an almost
complex structure on `M`, which would have to be invariant under `φ`.

* **Seam-compatible complex structures.** A complex structure `J` on `V` compatible with `σ_v`
  (`TauCeti.SmoothMappingTorus.exists_compatible_restrictSymplecticForm_fiberForm_contMDiff`) pulls
  back along the fibre inclusions `x ↦ [t, x]` to complex structures `K (t, ·)` on `TM`,
  compatible with `σ` and depending on the time `t`, for which `dφ⁻¹` is complex linear from
  `K (0, ·)` to `K (1, ·)` (`TauCeti.SmoothMappingTorus.verticalPullback`).
* **Unitary frames.** Along each cylinder the complex-linear part `v ↦ L v - K (L (i v))` of a
  frame `L` complex linear for a fixed compatible almost complex structure on `M` is a frame
  complex linear for `K`, and its unitarization is unitary
  (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_continuous_unitary_frame_of_frame`). Corrected by
  a path of complex automorphisms, its restriction to `γ₀` is a unitary reference frame carried
  along the seam by `dφ⁻¹`. The correction of frames of seamed cylinders keeps time-dependent
  complex structures
  (`TauCeti.IsSmoothSeamedCylinder.exists_isSeamedCylinderFrame_of_isSymplecticFrame`), so both
  cylinders carry unitary frames `χ` and `χ'` extending it.
* **The index.** Along `γ` the two frames differ by a loop `k` of complex automorphisms, and the
  index read in `χ'` is the index read in `χ` plus twice the winding of `det k`
  (`TauCeti.SmoothTwoForm.frameConleyZehnderIndex_mul_two_pi_eq_of_complex`).
* **The Chern number.** The differentials of the fibre inclusions carry `χ` and `χ'` to frames of
  the complex vector bundle `(V, J)` along the cylinders `[t, u (s, t)]` and `[t, u' (s, t)]`.
  These are periodic in `t`, since `[1, φ⁻¹ x] = [0, x]` and the frames are carried along the seam
  by `dφ⁻¹`; they agree along `γ₀` and differ by `k` along `γ`. So `2π c₁(V)[w]` is minus the
  winding of `det k` (`TauCeti.torusClutchingNumber_mul_two_pi_eq_of_rectangleTrans`).
* **Reference frames.** Changing the reference frame shifts the indices through `u` and `u'` by
  the same amount (`TauCeti.IsSmoothSeamedCylinder.conleyZehnderIndex_eq_add_maslovIndex`).

## Main results

* `TauCeti.IsSmoothSeamedCylinder.conleyZehnderIndex_eq_sub_two_mul_verticalTorusChernNumber`:
  the cylinder-change law for seamed cylinders.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. **3** (2005), 221–311, §3.1 (the covers of the space of sections of the
  mapping torus and their grading).
* M. Hutchings and M. Sullivan, *The periodic Floer homology of a Dehn twist*, Algebr. Geom.
  Topol. **5** (2005), 301–354, §2 (the vertical tangent bundle of a mapping torus).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7**, AMS, 1999, Lecture 2 (the Conley–Zehnder index in a trivialization and its
  change with the trivialization).
-/

public section

noncomputable section

open Bundle Set Module
open scoped Manifold ContDiff

namespace TauCeti

open SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {σ : SmoothTwoForm I M}
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

namespace SmoothTwoForm.IsNondegenerate

/-! ### Complex frames for a time-dependent complex structure -/

/-- **Complex frames for a time-dependent family of complex structures.** Let `K (t, x)` be complex
structures on the tangent spaces of `M` compatible with `σ` and depending continuously on `(t, x)`,
in the sense that they carry continuous families of tangent vectors to continuous families. Along
every continuous map `u` of the plane there is a unitary frame for `K`: real-linear isomorphisms
`Ψ z : G ≃ T_(u z) M`, continuous into the tangent bundle, complex linear for `K (z.2, u z)` and
carrying `Im ⟪·, ·⟫` to `σ`. It is the unitarization of the complex-linear part
`v ↦ L v - K (L (i v))` of a frame `L` of `(TM, J)` for a fixed compatible structure `J`, which is
injective since `J` and `K` are both tamed by `σ`. -/
private theorem exists_unitary_frame [T2Space M] [SigmaCompactSpace M]
    [Fact (finrank ℝ E = 2 * finrank ℂ G)] (h : σ.IsNondegenerate)
    {K : ∀ p : ℝ × M, AlmostComplexStructure (TangentSpace I p.2)}
    (hK : ∀ p, (h.symplecticFormAt p.2).Compatible (K p))
    (hKc : ∀ {g : (ℝ × ℝ) × G → ℝ × M} {v : ∀ q, TangentSpace I (g q).2}, Continuous g →
      (Continuous fun q ↦ (⟨(g q).2, v q⟩ : TangentBundle I M)) →
        Continuous fun q ↦ (⟨(g q).2, K (g q) (v q)⟩ : TangentBundle I M))
    {u : ℝ × ℝ → M} (hu : Continuous u) :
    ∃ Ψ : ∀ z, G ≃L[ℝ] TangentSpace I (u z), IsSymplecticFrame σ (imInnerSymplecticForm G) u Ψ ∧
      ∀ z v, Ψ z (Complex.I • v) = K (z.2, u z) (Ψ z v) := by
  obtain ⟨J, hJ⟩ := h.exists_compatible
  obtain ⟨L, hLc, hLJ⟩ := (J.toContMDiff 0).exists_continuous_frame (G := G) hu
  replace hLJ (z : ℝ × ℝ) (v : G) : L z (Complex.I • v) = J (u z) (L z v) :=
    (hLJ z v).trans (J.toContMDiff_apply 0 (u z) _)
  -- The complex-linear part `A z = L z - K ∘ L z ∘ i` of `L z` for `K (z.2, u z)`.
  let A (z : ℝ × ℝ) : G →ₗ[ℝ] TangentSpace I (u z) :=
    (L z).toLinearMap - (K (z.2, u z)).toLinearMap ∘ₗ (L z).toLinearMap ∘ₗ
      (Complex.smulIEquiv G).toLinearEquiv.toLinearMap
  have hA (z : ℝ × ℝ) (v : G) : A z v = L z v - K (z.2, u z) (L z (Complex.I • v)) := by
    simp [A, Complex.smulIEquiv_apply]
  have hAK (z : ℝ × ℝ) (v : G) : A z (Complex.I • v) = K (z.2, u z) (A z v) := by
    rw [hA, hA, map_sub, AlmostComplexStructure.apply_apply, smul_smul, Complex.I_mul_I, neg_smul,
      one_smul]
    simp only [map_neg, sub_neg_eq_add, add_comm]
  -- `A z` is injective: `L v = K (J (L v))` forces `K w = -J w` for `w = L v`, while `J` and `K`
  -- are both tamed by `σ`.
  have hAinj (z : ℝ × ℝ) : Function.Injective (A z) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ (L z).map_eq_zero_iff.1 ?_
    rw [hA, sub_eq_zero, hLJ] at hv
    by_contra hw
    have hKw : K (z.2, u z) (L z v) = -J (u z) (L z v) := by
      conv_lhs => rw [hv]
      rw [AlmostComplexStructure.apply_apply]
    have h₁ := (hK (z.2, u z)).associated_pos hw
    have h₂ := (hJ.compatibleAt (u z)).associated_pos hw
    simp only [hKw, map_neg, IsNondegenerate.symplecticFormAt_apply,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at h₁ h₂
    linarith
  have hdim (z : ℝ × ℝ) : finrank ℝ G = finrank ℝ (TangentSpace I (u z)) :=
    (L z).toLinearEquiv.finrank_eq
  let θ (z : ℝ × ℝ) : G ≃L[ℝ] TangentSpace I (u z) :=
    (LinearEquiv.ofBijective (A z) ⟨hAinj z,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hdim z)).1 (hAinj z)⟩)
      |>.toContinuousLinearEquiv
  have hθ (z : ℝ × ℝ) (v : G) : θ z v = L z v - K (z.2, u z) (L z (Complex.I • v)) := hA z v
  have hθc : Continuous fun q : (ℝ × ℝ) × G ↦ (⟨u q.1, θ q.1 q.2⟩ : TangentBundle I M) := by
    simp only [hθ]
    exact hLc.sub_totalSpace ℝ (hKc (g := fun q ↦ (q.1.2, u q.1)) (by fun_prop)
      (hLc.comp (continuous_fst.prodMk (continuous_const_smul _ |>.comp continuous_snd))))
  obtain ⟨Ψ, hΨc, hΨK, -, hΨσ, -⟩ := h.exists_continuous_unitary_frame_of_frame hu
    (K := fun z ↦ K (z.2, u z)) (fun z ↦ hK (z.2, u z)) hθc fun z v ↦ hAK z v
  exact ⟨Ψ, ⟨hΨc, fun z v w ↦ by rw [hΨσ, imInnerSymplecticForm_apply]⟩, hΨK⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A time-dependent family of maps of the tangent spaces takes the same values at equal points,
read in the common model of the tangent spaces. -/
private theorem apply_congr_point (K : ∀ p : ℝ × M, AlmostComplexStructure (TangentSpace I p.2))
    (t : ℝ) {a b : M} (hab : a = b) (v : E) : K (t, a) v = K (t, b) v := by
  subst hab
  rfl

omit [FiniteDimensional ℝ E] in
/-- The unitarization of a map into a tangent space only depends on the point and on the map. -/
private theorem unitarization_congr_point (h : σ.IsNondegenerate)
    (K : ∀ p : ℝ × M, AlmostComplexStructure (TangentSpace I p.2)) (t : ℝ) {a b : M}
    (hab : a = b) {L : G →ₗ[ℝ] TangentSpace I a} {L' : G →ₗ[ℝ] TangentSpace I b}
    (hL : ∀ v, L v = L' v) (v : G) :
    (h.symplecticFormAt a).unitarization (K (t, a)) L v =
      (h.symplecticFormAt b).unitarization (K (t, b)) L' v := by
  subst hab
  obtain rfl : L = L' := LinearMap.ext hL
  rfl

variable {f : M → M} {D : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I (f x)} {γ γ₀ : ℝ → M}
  {u : ℝ × ℝ → M}

omit [FiniteDimensional ℝ E] in
/-- **A seamed complex reference frame.** Let `u` be a smooth `f`-seamed cylinder ending along the
seamed path `γ₀`, and `K (t, ·)` complex structures for which the seam map `D` is complex linear
from `K (0, ·)` to `K (1, ·)`. A frame `Ψ` along `u` complex linear for `K` restricts along `γ₀` to
a frame which is carried along the seam by `D` up to a complex automorphism `Δ`; corrected by a
path of complex automorphisms from the identity to `Δ`, it is carried along the seam by `D`. -/
private theorem exists_complex_seamed_frame (hu : IsSmoothSeamedCylinder I f γ γ₀ u)
    {K : ∀ p : ℝ × M, AlmostComplexStructure (TangentSpace I p.2)}
    (hDK : ∀ x v, D x (K (0, x) v) = K (1, f x) (D x v))
    {Ψ : ∀ z, G ≃L[ℝ] TangentSpace I (u z)}
    (hΨ : Continuous fun q : (ℝ × ℝ) × G ↦ (⟨u q.1, Ψ q.1 q.2⟩ : TangentBundle I M))
    (hΨK : ∀ z v, Ψ z (Complex.I • v) = K (z.2, u z) (Ψ z v)) :
    ∃ c : ∀ t : unitInterval, G ≃L[ℝ] TangentSpace I (γ₀ t),
      (Continuous fun q : unitInterval × G ↦ (⟨γ₀ q.1, c q.1 q.2⟩ : TangentBundle I M)) ∧
      (∀ v, c 1 v = D (γ₀ 0) (c 0 v)) ∧ ∀ (t : unitInterval) v,
        c t (Complex.I • v) = K (t, γ₀ t) (c t v) := by
  have hγ₀ (t : unitInterval) : u (1, t) = γ₀ t := hu.apply_one t t.property
  have hγ₀₁ : f (γ₀ 0) = γ₀ 1 := by
    have h₀ := hγ₀ 0
    have h₁ := hγ₀ 1
    rw [Icc.coe_zero] at h₀
    rw [Icc.coe_one] at h₁
    rw [← h₀, ← h₁]
    exact (hu.seam 1 ⟨zero_le_one, le_rfl⟩).symm
  -- The restriction `c` of `Ψ` to the edge `s = 1`.
  let c (t : unitInterval) : G ≃L[ℝ] TangentSpace I (γ₀ t) := Ψ (1, t)
  have hcc : Continuous fun q : unitInterval × G ↦ (⟨γ₀ q.1, c q.1 q.2⟩ : TangentBundle I M) :=
    (hΨ.comp (f := fun q : unitInterval × G ↦ (((1 : ℝ), (q.1 : ℝ)), q.2))
      (by fun_prop)).congr fun q ↦ TotalSpace.ext (hγ₀ q.1) HEq.rfl
  have hcK (t : unitInterval) (v : G) : c t (Complex.I • v) = K (t, γ₀ t) (c t v) :=
    (hΨK (1, t) v).trans (apply_congr_point K t (hγ₀ t) _)
  -- Its defect `Δ = c(1)⁻¹ D c(0)` along the seam is a complex automorphism.
  let Δ : G ≃L[ℝ] G := ((c 0).trans (D (γ₀ 0))).trans (c 1).symm
  have hΔ (v : G) : Δ (Complex.I • v) = Complex.I • Δ v :=
    trans_symm_apply_map_of_intertwine hγ₀₁ (K := fun x ↦ K (1, x))
      (fun w ↦ by simp only [ContinuousLinearEquiv.trans_apply, hcK, Icc.coe_zero, hDK])
      (fun w ↦ hcK 1 w) v
  obtain ⟨P, hPc, hP₀, hP₁⟩ := ContinuousLinearEquiv.exists_continuous_path_refl
    (Δ.complexOfMapISmul hΔ)
  -- The frame `c ∘ P` is carried along the seam by `D`.
  have hPc' : Continuous fun t ↦ ((P t : G →L[ℂ] G).restrictScalars ℝ : G →L[ℝ] G) :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ G G ℝ ℝ).continuous.comp hPc
  refine ⟨fun t ↦ ((P t).restrictScalars ℝ).trans (c t),
    hcc.comp (continuous_fst.prodMk ((hPc'.comp continuous_fst).clm_apply continuous_snd)),
    fun v ↦ ?_, fun t v ↦ ?_⟩
  · simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.restrictScalars_apply,
      hP₀, hP₁, ContinuousLinearEquiv.refl_apply, ContinuousLinearEquiv.complexOfMapISmul_apply, Δ]
    exact (c 1).apply_symm_apply _
  · simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.restrictScalars_apply,
      map_smul, hcK]

omit [FiniteDimensional ℝ E] in
/-- **A seamed unitary reference frame.** Let `u` be a smooth `f`-seamed cylinder ending along the
seamed path `γ₀`, `D` a seam map preserving `σ`, and `K (t, ·)` complex structures compatible with
`σ` for which `D` is complex linear from `K (0, ·)` to `K (1, ·)`. A frame `Ψ` for `K` along `u`
gives a complex frame along `γ₀` carried along the seam by `D`
(`exists_complex_seamed_frame`); its unitarization is a unitary frame `ψ₀` along `γ₀` with
`ψ₀ 1 = D (γ₀ 0) ∘ ψ₀ 0`, since the unitarization is natural for `D`. -/
private theorem exists_unitary_seamed_frame (h : σ.IsNondegenerate)
    (hu : IsSmoothSeamedCylinder I f γ γ₀ u)
    (hDσ : ∀ x v w, σ.eval₂ (f x) (D x v) (D x w) = σ.eval₂ x v w)
    {K : ∀ p : ℝ × M, AlmostComplexStructure (TangentSpace I p.2)}
    (hK : ∀ p, (h.symplecticFormAt p.2).Compatible (K p))
    (hDK : ∀ x v, D x (K (0, x) v) = K (1, f x) (D x v))
    {Ψ : ∀ z, G ≃L[ℝ] TangentSpace I (u z)}
    (hΨ : Continuous fun q : (ℝ × ℝ) × G ↦ (⟨u q.1, Ψ q.1 q.2⟩ : TangentBundle I M))
    (hΨK : ∀ z v, Ψ z (Complex.I • v) = K (z.2, u z) (Ψ z v)) :
    ∃ ψ₀ : ∀ t : unitInterval, G ≃L[ℝ] TangentSpace I (γ₀ t),
      IsSymplecticFrame σ (imInnerSymplecticForm G) (fun t : unitInterval ↦ γ₀ t) ψ₀ ∧
      (∀ v, ψ₀ 1 v = D (γ₀ 0) (ψ₀ 0 v)) ∧ ∀ (t : unitInterval) v,
        ψ₀ t (Complex.I • v) = K (t, γ₀ t) (ψ₀ t v) := by
  have hγ₀₁ : f (γ₀ 0) = γ₀ 1 := by
    rw [← hu.apply_one 0 ⟨le_rfl, zero_le_one⟩, ← hu.apply_one 1 ⟨zero_le_one, le_rfl⟩]
    exact (hu.seam 1 ⟨zero_le_one, le_rfl⟩).symm
  obtain ⟨c, hcc, hc₁, hcK⟩ := exists_complex_seamed_frame hu hDK hΨ hΨK
  obtain ⟨ψ₀, hψ₀c, hψ₀K, -, hψ₀σ, hψ₀⟩ := h.exists_continuous_unitary_frame_of_frame
    (f := fun t : unitInterval ↦ γ₀ t) ((hu.contMDiff.continuous.comp
      (by fun_prop : Continuous fun t : unitInterval ↦ ((1 : ℝ), (t : ℝ)))).congr
        fun t ↦ hu.apply_one t t.property)
    (K := fun t ↦ K (t, γ₀ t)) (fun t ↦ hK ((t : ℝ), γ₀ t)) hcc hcK
  refine ⟨ψ₀, ⟨hψ₀c, fun t v w ↦ by rw [hψ₀σ, imInnerSymplecticForm_apply]⟩, fun v ↦ ?_, hψ₀K⟩
  -- The unitarization is natural for the seam map, which carries `σ` and `K (0, ·)` to `σ` and
  -- `K (1, ·)`.
  have hnat : (h.symplecticFormAt (f (γ₀ 0))).unitarization (K (1, f (γ₀ 0)))
      ((D (γ₀ 0)).toLinearMap ∘ₗ (c 0).toLinearMap) v =
        D (γ₀ 0) ((h.symplecticFormAt (γ₀ 0)).unitarization (K (0, γ₀ 0)) (c 0).toLinearMap v) :=
    SymplecticForm.unitarization_comp (D (γ₀ 0)).toLinearMap (fun a b ↦ by
      simp only [IsNondegenerate.symplecticFormAt_apply]; exact hDσ _ a b) (fun a ↦ hDK _ a) _ v
  have hcong := unitarization_congr_point h K 1 hγ₀₁
    (L := (D (γ₀ 0)).toLinearMap ∘ₗ (c 0).toLinearMap) (L' := (c 1).toLinearMap)
    (fun w ↦ (hc₁ w).symm) v
  rw [hψ₀, hψ₀]
  exact hcong.symm.trans hnat

/-- **Complex frames of two seamed cylinders extending a common unitary reference frame.** For two
smooth `f`-seamed cylinders `u` and `u'` from `γ` to `γ₀`, a seam map `D` preserving `σ`, and
complex structures `K (t, ·)` compatible with `σ`, depending continuously on `(t, x)`, for which `D`
is complex linear from `K (0, ·)` to `K (1, ·)`, there are a unitary reference frame `ψ₀` along
`γ₀`, carried along the seam by `D`, and frames of both seamed cylinders extending it which are
complex linear for `K (z.2, ·)`. -/
private theorem exists_complex_isSeamedCylinderFrame [T2Space M] [SigmaCompactSpace M]
    [Fact (finrank ℝ E = 2 * finrank ℂ G)] (h : σ.IsNondegenerate) {u' : ℝ × ℝ → M}
    (hu : IsSmoothSeamedCylinder I f γ γ₀ u) (hu' : IsSmoothSeamedCylinder I f γ γ₀ u')
    (hD : Continuous fun v : TangentBundle I M ↦ (⟨f v.proj, D v.proj v.snd⟩ : TangentBundle I M))
    (hDσ : ∀ x v w, σ.eval₂ (f x) (D x v) (D x w) = σ.eval₂ x v w)
    {K : ∀ p : ℝ × M, AlmostComplexStructure (TangentSpace I p.2)}
    (hK : ∀ p, (h.symplecticFormAt p.2).Compatible (K p))
    (hKc : ∀ {g : (ℝ × ℝ) × G → ℝ × M} {v : ∀ q, TangentSpace I (g q).2}, Continuous g →
      (Continuous fun q ↦ (⟨(g q).2, v q⟩ : TangentBundle I M)) →
        Continuous fun q ↦ (⟨(g q).2, K (g q) (v q)⟩ : TangentBundle I M))
    (hDK : ∀ x v, D x (K (0, x) v) = K (1, f x) (D x v)) :
    ∃ (ψ₀ : ∀ t : unitInterval, G ≃L[ℝ] TangentSpace I (γ₀ t))
      (_ : IsSymplecticFrame σ (imInnerSymplecticForm G) (fun t : unitInterval ↦ γ₀ t) ψ₀)
      (_ : ∀ v, ψ₀ 1 v = D (γ₀ 0) (ψ₀ 0 v))
      (χ : ∀ z, G ≃L[ℝ] TangentSpace I (u z)) (χ' : ∀ z, G ≃L[ℝ] TangentSpace I (u' z)),
      IsSymplecticFrame σ (imInnerSymplecticForm G) u χ ∧
      IsSeamedCylinderFrame σ (imInnerSymplecticForm G) D u ψ₀ (fun p ↦ χ ((p.1 : ℝ), (p.2 : ℝ))) ∧
      (∀ z v, χ z (Complex.I • v) = K (z.2, u z) (χ z v)) ∧
      IsSymplecticFrame σ (imInnerSymplecticForm G) u' χ' ∧
      IsSeamedCylinderFrame σ (imInnerSymplecticForm G) D u' ψ₀
        (fun p ↦ χ' ((p.1 : ℝ), (p.2 : ℝ))) ∧
      ∀ z v, χ' z (Complex.I • v) = K (z.2, u' z) (χ' z v) := by
  obtain ⟨Ψ, hΨ, hΨK⟩ := exists_unitary_frame h hK hKc hu.contMDiff.continuous
  obtain ⟨Ψ', hΨ', hΨK'⟩ := exists_unitary_frame h hK hKc hu'.contMDiff.continuous
  obtain ⟨ψ₀, hψ₀, hψ₀₁, hψ₀K⟩ := exists_unitary_seamed_frame h hu hDσ hK hDK hΨ.continuous hΨK
  obtain ⟨χ, hχs, hχ, hχK⟩ := hu.exists_isSeamedCylinderFrame_of_isSymplecticFrame hD hDσ hΨ hψ₀
    hψ₀₁ (j := (Complex.I • ·)) (K := fun p ↦ K p) hDK hΨK hψ₀K
  obtain ⟨χ', hχs', hχ', hχK'⟩ := hu'.exists_isSeamedCylinderFrame_of_isSymplecticFrame hD hDσ hΨ'
    hψ₀ hψ₀₁ (j := (Complex.I • ·)) (K := fun p ↦ K p) hDK hΨK' hψ₀K
  exact ⟨ψ₀, hψ₀, hψ₀₁, χ, χ', hχs, hχ, hχK, hχs', hχ', hχK'⟩

end SmoothTwoForm.IsNondegenerate

namespace SmoothMappingTorus

variable [T2Space M] [LocallyCompactSpace M] {φ : M ≃ₘ⟮I, I⟯ M}

omit [FiniteDimensional ℂ G] in
/-- The pullback of a smooth complex structure `J` on the vertical tangent bundle of the mapping
torus to the fibres carries continuous families of tangent vectors to continuous families. -/
private theorem continuous_verticalPullback_apply :
    letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
    letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
    ∀ (J : Bundle.ContinuousComplexStructure (Fin (finrank ℝ E) → ℝ)
        (fun y : SmoothMappingTorus φ ↦ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker)),
      ContMDiff (𝓘(ℝ).prod I)
        ((𝓘(ℝ).prod I).prod 𝓘(ℝ, (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))) ∞
        (fun y ↦ TotalSpace.mk' ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
          (E := fun y ↦ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker →L[ℝ]
            (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker) y (J y)) →
      ∀ {g : (ℝ × ℝ) × G → ℝ × M} {v : ∀ q, TangentSpace I (g q).2}, Continuous g →
        (Continuous fun q ↦ (⟨(g q).2, v q⟩ : TangentBundle I M)) →
          Continuous fun q ↦ (⟨(g q).2,
            verticalPullback (fun y ↦ J.almostComplexStructureAt y) (g q) (v q)⟩ :
              TangentBundle I M) := by
  let := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
  let := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
  intro J hJ g v hg hv
  -- `J` as a family of almost complex structures, smooth with a dummy real parameter.
  have hJ' : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      ((𝓘(ℝ).prod I).prod 𝓘(ℝ, (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))) ∞
      (fun r : ℝ × SmoothMappingTorus φ ↦
        TotalSpace.mk' ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
          (E := fun y ↦ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker →L[ℝ]
            (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker)
          r.2 (J.almostComplexStructureAt r.2).toLinearMap.toContinuousLinearMap) :=
    (hJ.comp contMDiff_snd).congr fun r ↦ congrArg (TotalSpace.mk' _ r.2)
      (ContinuousLinearMap.ext fun w ↦ J.almostComplexStructureAt_apply _ _)
  have hK : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun r : ℝ × (ℝ × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) r.2.2
        (LinearMap.toContinuousLinearMap
          (verticalPullback (fun y ↦ J.almostComplexStructureAt y) r.2).toLinearMap)) :=
    fun r ↦ contMDiffAt_verticalPullback (IΛ := 𝓘(ℝ)) (J := fun _ y ↦ J.almostComplexStructureAt y)
      (hJ' _)
  have hKg := (hK.of_le (by simp)).comp
    (contMDiff_zero_iff.2 (continuous_const (y := (0 : ℝ)) |>.prodMk hg) :
      ContMDiff 𝓘(ℝ, (ℝ × ℝ) × G) (𝓘(ℝ).prod (𝓘(ℝ).prod I)) 0 fun q ↦ ((0 : ℝ), g q))
  exact contMDiff_zero_iff.1 (hKg.clm_bundle_apply (contMDiff_zero_iff.2 hv))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Two vectors of the vertical tangent bundle over equal points with equal underlying tangent
vectors are the same point of its total space. -/
private theorem totalSpace_mk_eq {y y' : SmoothMappingTorus φ} (hy : y = y')
    {w : (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker}
    {w' : (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y').ker}
    (hw : (w : TangentSpace (𝓘(ℝ).prod I) y) = (w' : TangentSpace (𝓘(ℝ).prod I) y')) :
    TotalSpace.mk' (Fin (finrank ℝ E) → ℝ)
        (E := fun y ↦ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker) y w =
      TotalSpace.mk' (Fin (finrank ℝ E) → ℝ) y' w' := by
  subst hy
  rw [Subtype.ext hw]

omit [FiniteDimensional ℝ E] in
/-- **The seam of the vertical bundle.** Since `[1, φ⁻¹ x] = [0, x]`, the differential of the fibre
inclusion at time `1` and `φ⁻¹ x`, after the differential of `φ⁻¹`, is the differential of the fibre
inclusion at time `0` and `x`, as points of the vertical bundle. -/
private theorem mk_mfderivMkEquiv_one {x y : M} (hxy : y = φ.symm x) {v : TangentSpace I x}
    {w : TangentSpace I y} (hvw : w = mfderiv I I φ.symm x v) :
    TotalSpace.mk' (Fin (finrank ℝ E) → ℝ)
        (E := fun y ↦ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker)
        (mk φ 1 y) (mfderivMkEquiv φ 1 y w) =
      TotalSpace.mk' (Fin (finrank ℝ E) → ℝ) (mk φ 0 x) (mfderivMkEquiv φ 0 x v) := by
  subst hxy hvw
  refine totalSpace_mk_eq (by simpa using mk_add_one φ 0 (φ.symm x)) ?_
  have h := mfderiv_mk_add_one_mfderiv_symm φ (by simp) 0 x v
  rw [zero_add] at h
  rw [coe_mfderivMkEquiv_apply, coe_mfderivMkEquiv_apply, h]

/-- **Frames of the vertical bundle along a cylinder.** A frame `χ` of `TM` along a map `u` of the
plane, complex linear for the pullback of a complex structure `J` on the vertical bundle, is carried
by the differentials of the fibre inclusions `x ↦ [t, x]` to a frame `Θ` of the complex vector
bundle `(V, J)` along `(s, t) ↦ [t, u (s, t)]`, continuous when `χ` is. -/
private theorem exists_verticalFrame [Fact (finrank ℝ (Fin (finrank ℝ E) → ℝ) = 2 * finrank ℂ G)] :
    letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
    letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
    ∀ (J : Bundle.ContinuousComplexStructure (Fin (finrank ℝ E) → ℝ)
        (fun y : SmoothMappingTorus φ ↦ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker))
      {u : ℝ × ℝ → M} {χ : ∀ z, G ≃L[ℝ] TangentSpace I (u z)},
      (Continuous fun q : (ℝ × ℝ) × G ↦ (⟨u q.1, χ q.1 q.2⟩ : TangentBundle I M)) →
      (∀ z v, χ z (Complex.I • v) =
        verticalPullback (fun y ↦ J.almostComplexStructureAt y) (z.2, u z) (χ z v)) →
      ∃ Θ : ∀ z, G ≃L[ℂ] J.Fiber (mk φ z.2 (u z)),
        (Continuous fun q : (ℝ × ℝ) × G ↦ TotalSpace.mk' G (mk φ q.1.2 (u q.1)) (Θ q.1 q.2)) ∧
        ∀ z v, J.totalSpaceHomeomorph G (TotalSpace.mk' G (mk φ z.2 (u z)) (Θ z v)) =
          TotalSpace.mk' (Fin (finrank ℝ E) → ℝ) (mk φ z.2 (u z))
            (mfderivMkEquiv φ z.2 (u z) (χ z v)) := by
  let := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
  let := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
  intro J u χ hχ hχK
  -- The real frame `dι_t ∘ χ z` of the vertical bundle, read in the fibres of `J.Fiber`.
  let R (z : ℝ × ℝ) : G ≃L[ℝ] J.Fiber (mk φ z.2 (u z)) :=
    (χ z).trans (((mfderivMkEquiv φ z.2 (u z)).toContinuousLinearEquiv).trans
      (J.fiberEquiv _).symm)
  have hR (z : ℝ × ℝ) (v : G) : J.fiberEquiv _ (R z v) = mfderivMkEquiv φ z.2 (u z) (χ z v) := by
    simp [R]
  have hRI (z : ℝ × ℝ) (v : G) : R z (Complex.I • v) = Complex.I • R z v := by
    apply (J.fiberEquiv _).injective
    rw [Bundle.ContinuousComplexStructure.fiberEquiv_I_smul, hR, hR, hχK,
      mfderivMkEquiv_verticalPullback_apply,
      Bundle.ContinuousComplexStructure.almostComplexStructureAt_apply]
  refine ⟨fun z ↦ (R z).complexOfMapISmul (hRI z), ?_, fun z v ↦ ?_⟩
  · refine ((J.totalSpaceHomeomorph G).symm.continuous.comp
      ((contMDiff_totalSpace_mfderivMkEquiv φ).continuous.comp
        (f := fun q : (ℝ × ℝ) × G ↦ (q.1.2, (⟨u q.1, χ q.1 q.2⟩ : TangentBundle I M)))
        (by fun_prop))).congr fun q ↦ ?_
    simp only [Function.comp_apply,
      Bundle.ContinuousComplexStructure.totalSpaceHomeomorph_symm_apply,
      ContinuousLinearEquiv.complexOfMapISmul_apply]
    rw [← hR, ContinuousLinearEquiv.symm_apply_apply]
  · rw [Bundle.ContinuousComplexStructure.totalSpaceHomeomorph_apply,
      ContinuousLinearEquiv.complexOfMapISmul_apply, hR]

omit [FiniteDimensional ℝ E] in
/-- A vector of the vertical bundle `dι_t v` only depends on the point and on `v`. -/
private theorem mk_mfderivMkEquiv_congr {t : ℝ} {x x' : M} (hx : x = x') (v : E) :
    TotalSpace.mk' (Fin (finrank ℝ E) → ℝ)
        (E := fun y ↦ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker)
        (mk φ t x) (mfderivMkEquiv φ t x v) =
      TotalSpace.mk' (Fin (finrank ℝ E) → ℝ) (mk φ t x') (mfderivMkEquiv φ t x' v) := by
  subst hx
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] in
/-- The fibre inclusions commute with the concatenation of maps of the plane. -/
private theorem mk_rectangleTrans (a b : ℝ × ℝ → M) (z : ℝ × ℝ) :
    mk φ z.2 (rectangleTrans a b z) =
      rectangleTrans (fun z ↦ mk φ z.2 (a z)) (fun z ↦ mk φ z.2 (b z)) z := by
  -- The concatenation keeps the second coordinate.
  have hsnd : rectangleTrans (fun z : ℝ × ℝ ↦ z.2) (fun z ↦ z.2) z = z.2 := by
    rcases lt_or_ge z.1 (2 / 3) with hz | hz
    · rw [rectangleTrans_eq_left (fun _ ↦ rfl) hz]
      rfl
    · rw [rectangleTrans_eq_right (fun _ ↦ rfl) (by linarith)]
      rfl
  have hpair : rectangleTrans (fun z ↦ (z.2, a z)) (fun z ↦ (z.2, b z)) z =
      (z.2, rectangleTrans a b z) :=
    Prod.ext ((apply_rectangleTrans Prod.fst _ _ z).trans hsnd)
      (apply_rectangleTrans Prod.snd _ _ z)
  have h := apply_rectangleTrans (Function.uncurry (mk φ)) (fun z ↦ (z.2, a z))
    (fun z ↦ (z.2, b z)) z
  rw [hpair] at h
  exact h

/-- **The clutching number of the swept torus from complex frames of two seamed cylinders.** Let
`u` and `u'` be smooth `φ⁻¹`-seamed cylinders from `γ` to `γ₀`, and `χ`, `χ'` frames of them
extending the same reference frame, complex linear for the pullback of a complex structure `J` on
the vertical bundle, which differ along `γ` by a loop `k` of complex automorphisms. Then the torus
`w = [t, rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' (s, t)]` swept in the mapping torus
has `2π` times its clutching number for `J` equal to minus the winding of `det k`. -/
private theorem torusClutchingNumber_mul_two_pi_eq
    [Fact (finrank ℝ (Fin (finrank ℝ E) → ℝ) = 2 * finrank ℂ G)] :
    letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
    letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
    ∀ (J : Bundle.ContinuousComplexStructure (Fin (finrank ℝ E) → ℝ)
        (fun y : SmoothMappingTorus φ ↦ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker))
      {D : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I (φ.symm x)},
      (∀ x v, D x v = mfderiv I I φ.symm x v) →
      ∀ {γ γ₀ : ℝ → M} {u u' : ℝ × ℝ → M} {ψ₀ : ∀ t : unitInterval, G ≃L[ℝ] TangentSpace I (γ₀ t)}
        {χ : ∀ z, G ≃L[ℝ] TangentSpace I (u z)} {χ' : ∀ z, G ≃L[ℝ] TangentSpace I (u' z)},
      IsSmoothSeamedCylinder I φ.symm γ γ₀ u → IsSmoothSeamedCylinder I φ.symm γ γ₀ u' →
      IsSymplecticFrame σ (imInnerSymplecticForm G) u χ →
      IsSeamedCylinderFrame σ (imInnerSymplecticForm G) D u ψ₀ (fun p ↦ χ ((p.1 : ℝ), (p.2 : ℝ))) →
      (∀ z v, χ z (Complex.I • v) =
        verticalPullback (fun y ↦ J.almostComplexStructureAt y) (z.2, u z) (χ z v)) →
      IsSymplecticFrame σ (imInnerSymplecticForm G) u' χ' →
      IsSeamedCylinderFrame σ (imInnerSymplecticForm G) D u' ψ₀
        (fun p ↦ χ' ((p.1 : ℝ), (p.2 : ℝ))) →
      (∀ z v, χ' z (Complex.I • v) =
        verticalPullback (fun y ↦ J.almostComplexStructureAt y) (z.2, u' z) (χ' z v)) →
      ∀ {k : unitInterval → G ≃L[ℂ] G}, (∀ (t : unitInterval) v, χ (0, t) v = χ' (0, t) (k t v)) →
      ∀ {θ : unitInterval → ℝ}, Continuous θ → (∀ t, Circle.exp (θ t) = (k t).normalizedDet) →
      ∀ {w : C(Fin 2 → unitInterval, SmoothMappingTorus φ)},
      (∀ y, w y = mk φ (y 1)
        (rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' ((y 0 : ℝ), (y 1 : ℝ)))) →
      (torusClutchingNumber G J.Fiber w : ℝ) * (2 * Real.pi) = θ 0 - θ 1 := by
  let := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
  let := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
  intro J D hDφ γ γ₀ u u' ψ₀ χ χ' hu hu' hχs hχ hχK hχs' hχ' hχK' k hk θ hθ hθk w hw
  obtain ⟨Θ, hΘc, hΘ⟩ := exists_verticalFrame J hχs.continuous hχK
  obtain ⟨Θ', hΘc', hΘ'⟩ := exists_verticalFrame J hχs'.continuous hχK'
  have hinj := (J.totalSpaceHomeomorph G).injective
  refine torusClutchingNumber_mul_two_pi_eq_of_rectangleTrans
    (u := fun z ↦ mk φ z.2 (u z)) (u' := fun z ↦ mk φ z.2 (u' z))
    (fun t ↦ by simp only [hu.apply_zero, hu'.apply_zero])
    (fun y ↦ (hw y).trans (mk_rectangleTrans _ _ ((y 0 : ℝ), (y 1 : ℝ)))) hΘc hΘc'
    (fun s hs v ↦ hinj ?_)
    (fun s hs v ↦ hinj ?_) (fun t ht v ↦ hinj ?_) (fun t v ↦ hinj ?_) hθ hθk
  · rw [hΘ, hΘ]
    exact mk_mfderivMkEquiv_one (hu.seam s hs) ((hχ.seam ⟨s, hs⟩ v).trans (hDφ _ _))
  · rw [hΘ', hΘ']
    exact mk_mfderivMkEquiv_one (hu'.seam s hs) ((hχ'.seam ⟨s, hs⟩ v).trans (hDφ _ _))
  · -- Along `γ₀` both frames are the reference frame.
    rw [hΘ, hΘ', show χ (1, t) v = χ' (1, t) v from
      (hχ.apply_one ⟨t, ht⟩ v).trans (hχ'.apply_one ⟨t, ht⟩ v).symm]
    exact mk_mfderivMkEquiv_congr ((hu.apply_one t ht).trans (hu'.apply_one t ht).symm) _
  · -- Along `γ` the frames differ by `k`.
    rw [hΘ, hΘ', hk]
    exact mk_mfderivMkEquiv_congr ((hu.apply_zero t).trans (hu'.apply_zero t).symm) _

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] in
/-- The square glued from two smooth `φ⁻¹`-seamed cylinders from `γ` to `γ₀`, `u` run backwards
followed by `u'`, sweeps a map of the torus into the mapping torus: it agrees on the left and right
edges, where it runs along `γ₀`, and on the top and bottom edges, by the seam relation. -/
private theorem rectangleTrans_mk_apply_eq {γ γ₀ : ℝ → M} {u u' : ℝ × ℝ → M}
    (hu : IsSmoothSeamedCylinder I φ.symm γ γ₀ u) (hu' : IsSmoothSeamedCylinder I φ.symm γ γ₀ u')
    {w : C(Fin 2 → unitInterval, SmoothMappingTorus φ)}
    (hw : ∀ y, w y = mk φ (y 1)
      (rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' ((y 0 : ℝ), (y 1 : ℝ)))) :
    (∀ t, w ![1, t] = w ![0, t]) ∧ ∀ s, w ![s, 1] = w ![s, 0] := by
  have hcyl := hu.comp_prodMap_one_sub_trans hu'
  refine ⟨fun t ↦ ?_, fun s ↦ ?_⟩ <;> rw [hw, hw] <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Icc.coe_one, Icc.coe_zero]
  · rw [hcyl.apply_one t t.property, hcyl.apply_zero, hu.apply_one t t.property]
  · rw [hcyl.seam s s.property]
    simpa using mk_add_one φ 0 (φ.symm _)

end SmoothMappingTorus

open SmoothMappingTorus

variable [T2Space M] [LocallyCompactSpace M] [SigmaCompactSpace M] {φ : M ≃ₘ⟮I, I⟯ M}
  {D : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I (φ.symm x)} {γ γ₀ : ℝ → M}
  {u u' : ℝ × ℝ → M}

/-- The cylinder-change law for a unitary seamed reference frame, which is complex linear for the
pullback of a compatible complex structure on the vertical bundle. -/
private theorem IsSmoothSeamedCylinder.exists_conleyZehnderIndex_eq_sub_two_mul
    [Fact (finrank ℝ (Fin (finrank ℝ E) → ℝ) = 2 * finrank ℂ G)]
    (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) (h : σ.IsNondegenerate)
    (hD : Continuous fun v : TangentBundle I M ↦
      (⟨φ.symm v.proj, D v.proj v.snd⟩ : TangentBundle I M))
    (hDσ : ∀ x v w, σ.eval₂ (φ.symm x) (D x v) (D x w) = σ.eval₂ x v w)
    (hDφ : ∀ x v, D x v = mfderiv I I φ.symm x v)
    (hu : IsSmoothSeamedCylinder I φ.symm γ γ₀ u) (hu' : IsSmoothSeamedCylinder I φ.symm γ γ₀ u')
    (G' : Type*) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
    [Fact (finrank ℝ (Fin (finrank ℝ E) → ℝ) = 2 * finrank ℂ G')]
    {w : C(Fin 2 → unitInterval, SmoothMappingTorus φ)}
    (hw : ∀ y, w y = SmoothMappingTorus.mk φ (y 1)
      (rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' ((y 0 : ℝ), (y 1 : ℝ))))
    {Φ : ∀ t : unitInterval, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ (t : unitInterval) u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) :
    ∃ (ψ₀ : ∀ t : unitInterval, G ≃L[ℝ] TangentSpace I (γ₀ t))
      (hψ₀ : IsSymplecticFrame σ (imInnerSymplecticForm G) (fun t : unitInterval ↦ γ₀ t) ψ₀)
      (hψ₀₁ : ∀ v, ψ₀ 1 v = D (γ₀ 0) (ψ₀ 0 v)),
      hu'.conleyZehnderIndex h hD hDσ hψ₀ hψ₀₁ hΦ hΦσ =
        hu.conleyZehnderIndex h hD hDσ hψ₀ hψ₀₁ hΦ hΦσ -
          2 * (verticalTorusChernNumber hσ h G' w : ℝ) := by
  have : Fact (finrank ℝ E = 2 * finrank ℂ G) := ⟨by
    simpa only [finrank_fin_fun] using (Fact.out : finrank ℝ (Fin (finrank ℝ E) → ℝ) = _)⟩
  let := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
  let := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
  -- A compatible complex structure `J` on the vertical bundle and its pullback `K` to the fibres.
  obtain ⟨J, hJc, hJs⟩ := exists_compatible_restrictSymplecticForm_fiberForm_contMDiff (hσ := hσ) h
  set K := verticalPullback (fun y ↦ J.almostComplexStructureAt y)
  have hK (p : ℝ × M) : (h.symplecticFormAt p.2).Compatible (K p) :=
    (compatible_verticalPullback_iff (fun y ↦ J.almostComplexStructureAt y) (hσ := hσ) h p.1 p.2).2
      (hJc _)
  have hDK (x : M) (v : TangentSpace I x) : D x (K (0, x) v) = K (1, φ.symm x) (D x v) := by
    have h₁ := mfderiv_symm_verticalPullback (fun y ↦ J.almostComplexStructureAt y) 0 x v
    rw [zero_add] at h₁
    rw [hDφ, hDφ]
    exact h₁
  obtain ⟨ψ₀, hψ₀, hψ₀₁, χ, χ', hχs, hχ, hχK, hχs', hχ', hχK'⟩ :=
    IsNondegenerate.exists_complex_isSeamedCylinderFrame (G := G) h hu hu' hD hDσ hK
      (continuous_verticalPullback_apply J hJs) hDK
  refine ⟨ψ₀, hψ₀, hψ₀₁, ?_⟩
  rw [hu'.conleyZehnderIndex_eq h hD hDσ hψ₀ hψ₀₁ hχ',
    hu.conleyZehnderIndex_eq h hD hDσ hψ₀ hψ₀₁ hχ]
  -- Along `γ` the two frames differ by a loop `k` of complex automorphisms.
  obtain ⟨k, hk, hχk⟩ := exists_continuous_complex_frame_change_of_intertwine
    (f := fun t : unitInterval ↦ γ t) (K := fun t ↦ K (t, γ t))
    (hχ.isSymplecticFrame_apply_zero hu).continuous
    (hχ'.isSymplecticFrame_apply_zero hu').continuous
    (fun t v ↦ (hχK (0, t) v).trans (IsNondegenerate.apply_congr_point K t (hu.apply_zero t) _))
    (fun t v ↦ (hχK' (0, t) v).trans (IsNondegenerate.apply_congr_point K t (hu'.apply_zero t) _))
  obtain ⟨θ, hθ⟩ := Circle.exists_lift
    (⟨⟨fun t ↦ (k t).normalizedDet, hk.normalizedDet⟩, rfl, rfl⟩ : Path _ _)
  have hm := frameConleyZehnderIndex_mul_two_pi_eq_of_complex (hχ.isSymplecticFrame_apply_zero hu)
    (hχ'.isSymplecticFrame_apply_zero hu') (trans_symm_zero_eq_trans_symm_one_of_seam (I := I)
      (γ := fun t : unitInterval ↦ γ t) (χ := fun t ↦ χ (0, t)) (χ' := fun t ↦ χ' (0, t))
      (D := D (γ 0)) (hχ.apply_zero_one hu) (hχ'.apply_zero_one hu')) hχk θ.continuous hθ hΦ hΦσ
  have hc := torusClutchingNumber_mul_two_pi_eq J hDφ hu hu' hχs hχ hχK hχs' hχ' hχK' hχk
    θ.continuous hθ hw
  obtain ⟨hR, hT⟩ := rectangleTrans_mk_apply_eq hu hu' hw
  rw [torusClutchingNumber_eq_verticalTorusChernNumber hσ h G' G w hR hT J
    fun y ↦ (hJc y).tames] at hc
  refine mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) ?_
  linear_combination hm + 2 * hc

/-- **The cylinder-change law for seamed cylinders.** Let `φ` be a diffeomorphism of `M` preserving
a nondegenerate two-form `σ`, with mapping torus `Y_φ = (ℝ × M) / ((t, x) ∼ (t + 1, φ⁻¹ x))`, let
`D = dφ⁻¹` be the seam map of `φ⁻¹`-seamed paths, `γ₀` a reference path with a seamed symplectic
frame `φ₀`, `φ₀ 1 = D (γ₀ 0) ∘ φ₀ 0`, and `u`, `u'` two smooth `φ⁻¹`-seamed cylinders from a
seamed path `γ` to `γ₀`. Glued, `u` run backwards followed by `u'`, they sweep the torus

`w (s, t) = [t, rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' (s, t)]`

in the mapping torus. Then for every continuous family `Φ` of linear maps along `γ` preserving `σ`,
the Conley–Zehnder index of `Φ` through `u'` is its index through `u` minus twice the first Chern
number of the vertical tangent bundle `(ker dp, σ_v)` of the mapping torus on `w`
(`TauCeti.SmoothMappingTorus.verticalTorusChernNumber`). -/
theorem IsSmoothSeamedCylinder.conleyZehnderIndex_eq_sub_two_mul_verticalTorusChernNumber
    (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) (h : σ.IsNondegenerate)
    (hD : Continuous fun v : TangentBundle I M ↦
      (⟨φ.symm v.proj, D v.proj v.snd⟩ : TangentBundle I M))
    (hDσ : ∀ x v w, σ.eval₂ (φ.symm x) (D x v) (D x w) = σ.eval₂ x v w)
    (hDφ : ∀ x v, D x v = mfderiv I I φ.symm x v)
    (hu : IsSmoothSeamedCylinder I φ.symm γ γ₀ u) (hu' : IsSmoothSeamedCylinder I φ.symm γ γ₀ u')
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {ω₀ : SymplecticForm W} {φ₀ : ∀ t : unitInterval, W ≃L[ℝ] TangentSpace I (γ₀ t)}
    (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀ t) φ₀)
    (hφ₀₁ : ∀ v, φ₀ 1 v = D (γ₀ 0) (φ₀ 0 v))
    (G' : Type*) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
    [Fact (finrank ℝ (Fin (finrank ℝ E) → ℝ) = 2 * finrank ℂ G')]
    {w : C(Fin 2 → unitInterval, SmoothMappingTorus φ)}
    (hw : ∀ y, w y = SmoothMappingTorus.mk φ (y 1)
      (rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' ((y 0 : ℝ), (y 1 : ℝ))))
    {Φ : ∀ t : unitInterval, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ (t : unitInterval) u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) :
    hu'.conleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ =
      hu.conleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ -
        2 * (verticalTorusChernNumber hσ h G' w : ℝ) := by
  let G₀ := EuclideanSpace ℂ (Fin (finrank ℝ E / 2))
  have : Fact (finrank ℝ (Fin (finrank ℝ E) → ℝ) = 2 * finrank ℂ G₀) :=
    ⟨by rw [finrank_fin_fun]; exact h.two_mul_finrank_euclideanSpace (γ₀ 0)⟩
  -- The law for a unitary seamed reference frame `ψ₀`.
  obtain ⟨ψ₀, hψ₀, hψ₀₁, hlaw⟩ := hu.exists_conleyZehnderIndex_eq_sub_two_mul (G := G₀) hσ h hD hDσ
    hDφ hu' G' hw hΦ hΦσ
  -- Change the reference frame to `ψ₀`, moved to the model `W` by a linear symplectomorphism.
  obtain ⟨e, he⟩ := SymplecticForm.exists_isSymplectomorphism ω₀ (imInnerSymplecticForm G₀)
    (((φ₀ 0).toLinearEquiv.finrank_eq).trans (ψ₀ 0).toLinearEquiv.finrank_eq.symm)
  have he' : ∀ v w, imInnerSymplecticForm G₀ (e.toContinuousLinearEquiv v)
      (e.toContinuousLinearEquiv w) = ω₀ v w := he.apply
  rw [hu'.conleyZehnderIndex_eq_add_maslovIndex h hD hDσ (hψ₀.trans _ he') (fun v ↦ hψ₀₁ _) hφ₀
      hφ₀₁ hΦ hΦσ, hu.conleyZehnderIndex_eq_add_maslovIndex h hD hDσ (hψ₀.trans _ he')
      (fun v ↦ hψ₀₁ _) hφ₀ hφ₀₁ hΦ hΦσ, hu'.conleyZehnderIndex_trans h hD hDσ hψ₀ hψ₀₁ _ he',
    hu.conleyZehnderIndex_trans h hD hDσ hψ₀ hψ₀₁ _ he', hlaw]
  ring

end TauCeti
