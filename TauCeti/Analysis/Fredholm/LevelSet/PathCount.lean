/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.FamilyOrientation
public import TauCeti.Analysis.Fredholm.LevelSet.Manifold
public import TauCeti.Geometry.Manifold.Orientation.Sign
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Fredholm.DeterminantLine.ParameterDirection
import TauCeti.Analysis.Fredholm.LevelSet.Inclusion
import TauCeti.Analysis.Fredholm.Stabilization
import TauCeti.Analysis.SpecialFunctions.SmoothTransition.StrictMono
import TauCeti.Geometry.Manifold.Degree.Global
import TauCeti.Geometry.Manifold.Orientation.TangentVector
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# The signed count of zeros along a regular path of Fredholm equations

Let `f : E × ℝ → F` be a family of equations between Banach spaces, with partial derivatives
`D z : E → F` and `P z : ℝ → F`, whose operators `D z` are Fredholm of index zero at the solutions
of `f z = c`. A solution with bijective `D z` is isolated in its slice `E × {t}`, and an
orientation of the determinant line of `D z` gives it a sign, the determinant sign
(`Module.Ray.detLineSign`). Suppose that the path is *regular*: at every solution the total
derivative `(D z).coprod (P z)` is onto. The operators `D z` may degenerate along the path, and
solutions may be born and die in pairs. This file proves that, for a continuous orientation of the
determinant lines over the solutions and a compact set of solutions, the signed number of solutions
is the same at both ends of the path.

* **The solution curve is oriented.** The solutions form a one-manifold, whose tangent line at `z`
  is the kernel of `(D z).coprod (P z)`. Orient it by the orientation of `det (D z)`, with the
  parameter direction first (`ContinuousLinearMap.detLineEquivKerCoprod`). Then the projection to
  the parameter has orientation sign at every solution `z` the determinant sign of `D z`, which is
  `0` where `D z` degenerates
  (`TauCeti.exists_orientation_levelSet_orientationSign_eq_detLineSign`).
* **The signed count is a degree.** If the projection of the solution curve to the parameter line is
  proper, the signed number of solutions over a nondegenerate parameter is its degree, so it is the
  same at any two nondegenerate parameters (`TauCeti.finsum_detLineSign_eq_of_isProperMap`).
* **Paths over `[0, 1]`.** In applications the family is regular and its solutions are compact only
  over `[0, 1]`, and only in an open set `U` of `E`. Reparametrizing the path by
  `Real.smoothTransition` makes it constant near both ends. It stays regular: the derivative of the
  reparametrization is positive on `(0, 1)`, and elsewhere `D z` is bijective by hypothesis. The
  previous statement applied to the new path, set to a value other than `c` off `U`, gives the
  invariance of the signed count (`TauCeti.finsum_detLineSign_zero_eq_one`).

So with the parameter first and outward normals first, the oriented boundary of the solution curve
over `[0, 1]` is the signed set of solutions at `1` minus that at `0`. This is how a signed count of
solutions of an elliptic problem of index zero, such as the Seiberg-Witten equations in a gauge
slice in expected dimension zero, is shown not to depend on the perturbation which makes it regular.

## Main results

* `TauCeti.exists_orientation_levelSet_orientationSign_eq_detLineSign`: the solution curve of a
  regular path has an orientation for which the sign of the parameter is the determinant sign.
* `TauCeti.finsum_detLineSign_eq_of_isProperMap`: the signed count is the same at any two
  nondegenerate parameters, if the solution curve is proper over the parameter line.
* `TauCeti.finite_setOf_mem_and_snd_eq`: a compact set of solutions has finitely many members over
  a nondegenerate parameter, so the signed counts here are finite sums.
* `TauCeti.finsum_detLineSign_zero_eq_one`: the signed counts at both ends of a regular path over
  `[0, 1]` with compact solution set agree.

## References

* S. Smale, *An infinite dimensional version of Sard's theorem*, Amer. J. Math. 87 (1965), 861–866
  (the degree of a proper Fredholm map through preimages of paths).
* K. D. Elworthy, A. J. Tromba, *Differential structures and Fredholm maps on Banach manifolds*,
  Global Analysis, Proc. Sympos. Pure Math. 15, AMS, 1970, 45–94 (oriented degree of Fredholm maps
  of index zero).
* S. K. Donaldson, P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, Sections 4.3 and 5.4 (regular paths and orientations of moduli spaces).
* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §5 (the signed count as a degree).
-/

public section

open Filter Set Topology Module Function
open scoped ContDiff Manifold

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {f : E × ℝ → F} {c : F} {D : E × ℝ → E →L[ℝ] F} {P : E × ℝ → ℝ →L[ℝ] F}

omit [CompleteSpace E] [CompleteSpace F] in
/-- Along the solutions of `f z = c` the total derivative of `f` is continuous, hence so are its
partial derivatives. -/
private theorem continuous_coprod_zeros
    (hf : ∀ z ∈ {z | f z = c}, HasStrictFDerivAt f ((D z).coprod (P z)) z)
    (hsmooth : ∀ z ∈ {z | f z = c}, ContDiffAt ℝ ∞ f z) :
    Continuous (fun z : {z | f z = c} ↦ D z) ∧ Continuous (fun z : {z | f z = c} ↦ P z) := by
  have hT : Continuous (fun z : {z | f z = c} ↦ (D z).coprod (P z)) := by
    have h (z : {z | f z = c}) : (D z).coprod (P z) = fderiv ℝ f z :=
      (hf z z.property).hasFDerivAt.fderiv.symm
    simp only [h]
    exact continuous_iff_continuousAt.2 fun z ↦
      ((hsmooth z z.property).continuousAt_fderiv (by simp)).comp continuous_subtypeVal.continuousAt
  constructor
  · simpa using hT.clm_comp (continuous_const (y := ContinuousLinearMap.inl ℝ E ℝ))
  · simpa using hT.clm_comp (continuous_const (y := ContinuousLinearMap.inr ℝ E ℝ))

/-- **The solution curve of a regular path is oriented by the determinant lines.** Let `f` be smooth
at the solutions of `f z = c`, with total derivative `(D z).coprod (P z)` onto and of index one, and
let `o` be a continuous orientation of the determinant lines of `D z` over the solutions. Then the
solution set, a one-manifold, has an orientation for which the projection to the parameter has sign
at `z` the determinant sign of `o z`. The sign is `0` at the solutions where `D z` is not
bijective. -/
theorem exists_orientation_levelSet_orientationSign_eq_detLineSign
    (hf : ∀ z ∈ {z | f z = c}, HasStrictFDerivAt f ((D z).coprod (P z)) z)
    (hFred : ∀ z ∈ {z | f z = c}, ((D z).coprod (P z)).IsFredholm)
    (hsurj : ∀ z ∈ {z | f z = c}, Surjective ((D z).coprod (P z)))
    (hindex : ∀ z ∈ {z | f z = c}, ((D z).coprod (P z)).index = (1 : ℕ))
    (hsmooth : ∀ z ∈ {z | f z = c}, ContDiffAt ℝ ∞ f z)
    (o : DetLineFamilyOrientation fun z : {z | f z = c} ↦ D z) :
    letI := levelSetChartedSpace hf hFred hsurj hindex
    haveI : IsManifold 𝓘(ℝ, Fin 1 → ℝ) 1 {z | f z = c} :=
      isManifold_levelSet hf hFred hsurj hindex fun z hz ↦ (hsmooth z hz).of_le (by simp)
    ∃ oZ : Manifold.Orientation 𝓘(ℝ, Fin 1 → ℝ) {z | f z = c} (Fin 1),
      ∀ z, Manifold.Orientation.orientationSign oZ Manifold.Orientation.real
        (fun z : {z | f z = c} ↦ z.val.2) z = (o z).detLineSign := by
  let _ := levelSetChartedSpace hf hFred hsurj hindex
  have : IsManifold 𝓘(ℝ, Fin 1 → ℝ) 1 {z | f z = c} :=
    isManifold_levelSet hf hFred hsurj hindex fun z hz ↦ (hsmooth z hz).of_le (by simp)
  obtain ⟨v, hv, hov⟩ := o.exists_isDetLineCoherentOn
  obtain ⟨hDc, hPc⟩ := continuous_coprod_zeros hf hsmooth
  have hker (z : {z | f z = c}) : finrank ℝ ((D z).coprod (P z)).ker = 1 :=
    (ContinuousLinearMap.finrank_ker_eq_iff_index_eq _ (hsurj z z.property)).2 (hindex z z.property)
  have hfin (z : {z | f z = c}) : FiniteDimensional ℝ (D z).ker := by
    have := (hFred z z.property).finite_ker
    exact FiniteDimensional.of_injective _
      (ContinuousLinearMap.kerCoprodHom_injective (D z) (P z))
  let ξ (z : {z | f z = c}) :=
    ContinuousLinearMap.detLineEquivKerCoprod (hsurj z z.property) (hker z) (v z)
  have hv0 (z : {z | f z = c}) : v z ≠ 0 := hv.ne_zero (mem_univ z)
  -- the tangent vectors `e z` of the zero set which the inclusion sends to the kernel vectors `ξ z`
  have hex (z : {z | f z = c}) : ∃ e : TangentSpace 𝓘(ℝ, Fin 1 → ℝ) z,
      mvfderiv 𝓘(ℝ, Fin 1 → ℝ) (Subtype.val : {z | f z = c} → E × ℝ) z e = ξ z :=
    (range_mfderiv_coe_levelSet hf hFred hsurj hindex z).ge (ξ z).property
  choose e he using hex
  have hcoe : ContMDiff 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, E × ℝ) ∞ (Subtype.val : {z | f z = c} → E × ℝ) :=
    contMDiff_coe_levelSet hf hFred hsurj hindex hsmooth
  -- the derivative of a functional on `E × ℝ` along `e z` is its value on `ξ z`
  have hl (l : E × ℝ →L[ℝ] ℝ) (z : {z | f z = c}) :
      mvfderiv 𝓘(ℝ, Fin 1 → ℝ) (fun z : {z | f z = c} ↦ l z) z (e z) = l (ξ z) := by
    have h := (l.hasMFDerivAt (x := (z : E × ℝ))).comp z
      ((hcoe z).mdifferentiableAt (by simp)).hasMFDerivAt
    exact (DFunLike.congr_fun h.mfderiv (e z)).trans (congrArg l (he z))
  have hdir : Manifold.Orientation.IsContinuousDirection 𝓘(ℝ, Fin 1 → ℝ) e := by
    refine Manifold.Orientation.isContinuousDirection_iff.2 fun a ↦ ?_
    have hξ : (ξ a : E × ℝ) ≠ 0 := fun h ↦ hv0 a
      ((LinearEquiv.map_eq_zero_iff _).1 (Subtype.ext h : ξ a = 0))
    obtain ⟨l, hla⟩ := SeparatingDual.exists_eq_one (R := ℝ) hξ
    refine ⟨fun z ↦ l z, (l.contMDiff.comp (hcoe.of_le (by simp))).contMDiffAt, ?_⟩
    have h := hv.eventually_mul_detLineEquivKerCoprod_pos (P := fun z : {z | f z = c} ↦ P z)
      (mem_univ a) hDc.continuousWithinAt hPc.continuousWithinAt (fun z ↦ hsurj z z.property) hker
      (l := l) (hla.trans_ne one_ne_zero)
    rw [nhdsWithin_univ] at h
    filter_upwards [h] with z hz
    rw [hl]
    exact pos_of_mul_pos_right hz (hla.symm ▸ zero_le_one)
  refine ⟨Manifold.Orientation.ofDirection (by simp) hdir, fun z ↦ ?_⟩
  rw [Manifold.Orientation.orientationSign_ofDirection_real, hov]
  have h := hl (ContinuousLinearMap.snd ℝ E ℝ) z
  rw [ContinuousLinearMap.coe_snd'] at h
  rw [h, ContinuousLinearMap.sign_snd_detLineEquivKerCoprod _ _ (hv0 z)]

/-- **The signed count of solutions over a nondegenerate parameter.** Let `f : E × ℝ → F` be smooth
at the solutions of `f z = c`, with partial derivatives `D z` Fredholm of index zero and total
derivative `(D z).coprod (P z)` onto, and let `o` be a continuous orientation of the determinant
lines of `D z` over the solutions. If the solution set is proper over the parameter line, then the
numbers of solutions over `a` and over `b`, counted with the determinant signs of `o`, agree, for
any parameters `a` and `b` at which every solution is nondegenerate. -/
theorem finsum_detLineSign_eq_of_isProperMap
    (hf : ∀ z ∈ {z | f z = c}, HasStrictFDerivAt f ((D z).coprod (P z)) z)
    (hFred : ∀ z ∈ {z | f z = c}, (D z).IsFredholm)
    (hindex : ∀ z ∈ {z | f z = c}, (D z).index = 0)
    (hsurj : ∀ z ∈ {z | f z = c}, Surjective ((D z).coprod (P z)))
    (hsmooth : ∀ z ∈ {z | f z = c}, ContDiffAt ℝ ∞ f z)
    (o : DetLineFamilyOrientation fun z : {z | f z = c} ↦ D z)
    (hproper : IsProperMap fun z : {z | f z = c} ↦ z.val.2) {a b : ℝ}
    (ha : ∀ z ∈ {z | f z = c}, z.2 = a → Bijective (D z))
    (hb : ∀ z ∈ {z | f z = c}, z.2 = b → Bijective (D z)) :
    ∑ᶠ (z : {z | f z = c}) (_ : z.val.2 = a), ((o z).detLineSign : ℤ) =
      ∑ᶠ (z : {z | f z = c}) (_ : z.val.2 = b), ((o z).detLineSign : ℤ) := by
  have hFred' (z) (hz : z ∈ {z | f z = c}) : ((D z).coprod (P z)).IsFredholm :=
    (hFred z hz).coprod_of_finiteDimensional _
  have hindex' (z) (hz : z ∈ {z | f z = c}) : ((D z).coprod (P z)).index = (1 : ℕ) := by
    have := (hFred z hz).finite_ker
    have := (hFred z hz).finite_coker
    rw [ContinuousLinearMap.index_coprod, hindex z hz, finrank_self, zero_add]
  let _ := levelSetChartedSpace hf hFred' hsurj hindex'
  have : IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ {z | f z = c} :=
    isManifold_levelSet hf hFred' hsurj hindex' hsmooth
  obtain ⟨oZ, hoZ⟩ := exists_orientation_levelSet_orientationSign_eq_detLineSign hf hFred' hsurj
    hindex' hsmooth o
  have hτ : ContMDiff 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ) ∞ (fun z : {z | f z = c} ↦ z.val.2) :=
    (ContinuousLinearMap.snd ℝ E ℝ).contMDiff.comp
      (contMDiff_coe_levelSet hf hFred' hsurj hindex' hsmooth)
  -- an end at which every zero is nondegenerate is a regular value of the parameter
  have hreg {t : ℝ} (ht : ∀ z ∈ {z | f z = c}, z.2 = t → Bijective (D z)) :
      IsRegularValue 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ) (fun z : {z | f z = c} ↦ z.val.2) t := by
    refine isRegularValue_iff.2 fun z hz ↦ isRegularPoint_iff.2 ?_
    by_contra h
    have hzero : ∀ s : SignType, (s : ℤ) = 0 → s = 0 := by decide
    have h0 := (hoZ z).symm.trans (Manifold.Orientation.orientationSign_of_not_isInvertible
      fun hi ↦ h hi.bijective.surjective)
    exact (Module.Ray.detLineSign_eq_zero_iff _).1 (hzero _ h0) (ht z z.property hz)
  have h := degreeAtRegularValue_eq_of_isRegularValue oZ Manifold.Orientation.real hτ hproper
    (hreg ha) (hreg hb)
  simpa only [degreeAtRegularValue_def, hoZ, mem_preimage, mem_singleton_iff] using h

/-- The parameter change `(x, t) ↦ (x, ψ t)` by the smooth transition `ψ`, which is constant outside
`(0, 1)`. -/
private noncomputable def flattenEnds (z : E × ℝ) : E × ℝ := (z.1, Real.smoothTransition z.2)

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- The flattening of the ends of the path is continuous. -/
private theorem continuous_flattenEnds : Continuous (flattenEnds : E × ℝ → E × ℝ) :=
  continuous_fst.prodMk (Real.smoothTransition.continuous.comp continuous_snd)

omit [CompleteSpace E] [CompleteSpace F] in
/-- Flattening the ends of the path multiplies the parameter derivative by that of the smooth
transition. -/
private theorem hasStrictFDerivAt_comp_flattenEnds {A : E →L[ℝ] F} {B : ℝ →L[ℝ] F} {z : E × ℝ}
    (hf : HasStrictFDerivAt f (A.coprod B) (flattenEnds z)) :
    HasStrictFDerivAt (f ∘ flattenEnds)
      (A.coprod (deriv Real.smoothTransition z.2 • B)) z := by
  have hψ : ContDiffAt ℝ 1 Real.smoothTransition z.2 := Real.smoothTransition.contDiffAt
  have h := hf.comp z (hasStrictFDerivAt_fst.prodMk
    ((hψ.hasStrictDerivAt_deriv one_ne_zero).hasStrictFDerivAt.comp z hasStrictFDerivAt_snd))
  exact h.congr_fderiv (by ext <;> simp [← map_smul])

/-- **Nondegenerate solutions are finite in number.** If `Z` is a compact set of solutions of
`f z = c` and the partial derivative `D z` is bijective at the points of `Z` over `t`, then there
are finitely many of these. -/
theorem finite_setOf_mem_and_snd_eq {Z : Set (E × ℝ)} (hZ : IsCompact Z) (hZf : ∀ z ∈ Z, f z = c)
    (hf : ∀ z ∈ Z, HasStrictFDerivAt f ((D z).coprod (P z)) z) {t : ℝ}
    (ht : ∀ z ∈ Z, z.2 = t → Bijective (D z)) : {z ∈ Z | z.2 = t}.Finite := by
  have hpair : Continuous fun x : E ↦ (x, t) := by fun_prop
  have hsub : (fun x : E ↦ (x, t)) ⁻¹' Z ⊆ (fun x ↦ f (x, t)) ⁻¹' {c} := fun x hx ↦ hZf _ hx
  have hfin : ((fun x : E ↦ (x, t)) ⁻¹' Z ∩ (fun x ↦ f (x, t)) ⁻¹' {c}).Finite := by
    refine IsCompact.finite_inter_preimage_of_hasFDerivAt (𝕜 := ℝ) (f' := fun x ↦ D (x, t))
      ?_ (fun x hx ↦ ?_) fun x hx ↦ ?_
    · rw [inter_eq_left.2 hsub]
      exact (hZ.image continuous_fst).of_isClosed_subset (hZ.isClosed.preimage hpair)
        fun x hx ↦ ⟨_, hx, rfl⟩
    · have h := (hf _ hx.1).hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))
      exact h.congr_fderiv (by ext; simp)
    · have hb := ht _ hx.1 rfl
      exact ⟨_, (ContinuousLinearEquiv.ofBijective (D (x, t)) (LinearMap.ker_eq_bot.2 hb.1)
        (LinearMap.range_eq_top.2 hb.2)).antilipschitzWith⟩
  rw [inter_eq_left.2 hsub] at hfin
  refine (hfin.image fun x ↦ (x, t)).subset ?_
  rintro ⟨x, s⟩ ⟨hx, rfl⟩
  exact ⟨x, hx, rfl⟩

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- If a compact set `Z` is pulled back along the flattening of the ends of the path, the result is
proper over the parameter line. -/
private theorem isProperMap_snd_of_flattenEnds {Z G : Set (E × ℝ)} (hZ : IsCompact Z)
    (hG : ∀ z, z ∈ G ↔ flattenEnds z ∈ Z) : IsProperMap fun z : G ↦ z.val.2 := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨by fun_prop, fun K hK ↦ ?_⟩
  have himage : Subtype.val '' ((fun z : G ↦ z.val.2) ⁻¹' K) =
      flattenEnds ⁻¹' Z ∩ Prod.snd ⁻¹' K := by
    ext z
    exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ ⟨(hG _).1 w.property, hw⟩,
      fun hz ↦ ⟨⟨z, (hG z).2 hz.1⟩, hz.2, rfl⟩⟩
  rw [Subtype.isCompact_iff, himage]
  exact ((hZ.image continuous_fst).prod hK).of_isClosed_subset
    ((hZ.isClosed.preimage continuous_flattenEnds).inter (hK.isClosed.preimage continuous_snd))
      fun z hz ↦ ⟨⟨_, hz.1, rfl⟩, hz.2⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
/-- Flattening the ends of the path does not change the slices over the fixed points of the smooth
transition, hence not the sums over them. -/
private theorem finsum_flattenEnds {Z G : Set (E × ℝ)} (hG : ∀ z, z ∈ G ↔ flattenEnds z ∈ Z)
    {t : ℝ} (ht : Real.smoothTransition t = t) (s : Z → ℤ) :
    ∑ᶠ (z : G) (_ : z.val.2 = t), s ⟨flattenEnds z, (hG z).1 z.property⟩ =
      ∑ᶠ (z : Z) (_ : z.val.2 = t), s z := by
  refine finsum_mem_eq_of_bijOn (s := {z : G | z.val.2 = t}) (t := {z : Z | z.val.2 = t})
    (fun z ↦ ⟨flattenEnds z, (hG z).1 z.property⟩)
    ⟨fun z hz ↦ ?_, fun z hz w hw hzw ↦ ?_, fun z hz ↦ ?_⟩ fun _ _ ↦ rfl
  · exact (congrArg Real.smoothTransition hz).trans ht
  · exact Subtype.ext (Prod.ext (congrArg (fun p : Z ↦ p.val.1) hzw) (Eq.trans hz hw.symm))
  · have hfix : flattenEnds z.val = z.val :=
      Prod.ext rfl ((congrArg Real.smoothTransition hz).trans (ht.trans (Eq.symm hz)))
    exact ⟨⟨z, (hG _).2 (hfix.symm ▸ z.property)⟩, hz, Subtype.ext hfix⟩

omit [CompleteSpace E] [CompleteSpace F] in
/-- At a parameter `t`, rescaling the parameter derivative `B` by the derivative of the smooth
transition keeps the total derivative onto, if the partial derivative `A` is onto for
`t ∉ (0, 1)`. -/
private theorem surjective_coprod_deriv_smoothTransition_smul {A : E →L[ℝ] F} {B : ℝ →L[ℝ] F}
    {t : ℝ} (hAB : Surjective (A.coprod B)) (hA : t ≤ 0 ∨ 1 ≤ t → Surjective A) :
    Surjective (A.coprod (deriv Real.smoothTransition t • B)) := by
  intro y
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · obtain ⟨⟨x, τ⟩, hx⟩ := hAB y
    have hne := (Real.smoothTransition.deriv_pos_iff.2 ht).ne'
    refine ⟨(x, (deriv Real.smoothTransition t)⁻¹ * τ), ?_⟩
    rw [← hx]
    simp [← map_smul, mul_inv_cancel_left₀ hne]
  · obtain ⟨x, hx⟩ := hA (by grind) y
    exact ⟨(x, 0), by simpa using hx⟩

omit [CompleteSpace E] [CompleteSpace F] in
/-- If there is a Fredholm operator of index zero from `E` to `F`, then on the complement of a
nonempty set `U` there is a constant different from `c`: either `F` is nontrivial, or `E` is zero
and the complement is empty. -/
private theorem exists_forall_notMem_ne {U : Set E} (hU : U.Nonempty) {A : E →L[ℝ] F}
    (hA : A.IsFredholm) (hindex : A.index = 0) (c : F) : ∃ d : F, ∀ x ∉ U, d ≠ c := by
  rcases subsingleton_or_nontrivial F with hF | hF
  · obtain ⟨z, hz⟩ := hU
    have := hA.finite_ker
    have hker : finrank ℝ A.ker = 0 := by
      rw [ContinuousLinearMap.index_eq_finrank_sub, finrank_zero_of_subsingleton (M := F ⧸ _)]
        at hindex
      simpa using hindex
    have hE (x : E) : x = 0 :=
      (Submodule.eq_bot_iff _).1 (Submodule.finrank_eq_zero.1 hker) x (Subsingleton.elim _ _)
    exact ⟨c, fun x hx ↦ (hx ((hE x).trans (hE z).symm ▸ hz)).elim⟩
  · obtain ⟨d, hd⟩ := exists_ne c
    exact ⟨d, fun _ _ ↦ hd⟩

/-- **The signed count of solutions is invariant along a regular path.** Let `Z` be the set of
solutions of `f (x, t) = c` with `x` in an open set `U` and `t ∈ [0, 1]`, and suppose that `Z` is
compact. Let `f` be smooth at the points of `Z`, with partial derivatives `D z` Fredholm of index
zero and total derivative `(D z).coprod (P z)` onto, and let `D z` be bijective at the solutions
over `0` and `1`. Then for every continuous orientation `o` of the determinant lines of `D z` over
`Z`, the numbers of solutions over `0` and over `1`, counted with the determinant signs of `o`,
agree. Both are finite sums by `TauCeti.finite_setOf_mem_and_snd_eq`. The operators `D z` may
degenerate for `t ∈ (0, 1)`. -/
theorem finsum_detLineSign_zero_eq_one {U : Set E} (hU : IsOpen U) {Z : Set (E × ℝ)}
    (hZ : Z = {z : E × ℝ | z.1 ∈ U ∧ z.2 ∈ Icc 0 1 ∧ f z = c})
    (hf : ∀ z ∈ Z, HasStrictFDerivAt f ((D z).coprod (P z)) z)
    (hFred : ∀ z ∈ Z, (D z).IsFredholm) (hindex : ∀ z ∈ Z, (D z).index = 0)
    (hsurj : ∀ z ∈ Z, Surjective ((D z).coprod (P z))) (hsmooth : ∀ z ∈ Z, ContDiffAt ℝ ∞ f z)
    (o : DetLineFamilyOrientation fun z : Z ↦ D z) (hcompact : IsCompact Z)
    (h0 : ∀ z ∈ Z, z.2 = 0 → Bijective (D z)) (h1 : ∀ z ∈ Z, z.2 = 1 → Bijective (D z)) :
    ∑ᶠ (z : Z) (_ : z.val.2 = 0), ((o z).detLineSign : ℤ) =
      ∑ᶠ (z : Z) (_ : z.val.2 = 1), ((o z).detLineSign : ℤ) := by
  classical
  have hmem (z : E × ℝ) : z ∈ Z ↔ z.1 ∈ U ∧ z.2 ∈ Icc 0 1 ∧ f z = c := by rw [hZ]; rfl
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp only [finsum_of_isEmpty]
  -- the path with flattened ends, set off `U` to a value which creates no new solutions
  obtain ⟨d, hd⟩ := exists_forall_notMem_ne ⟨_, ((hmem z₀).1 hz₀).1⟩ (hFred _ hz₀) (hindex _ hz₀) c
  let g : E × ℝ → F := fun z ↦ if z.1 ∈ U then f (flattenEnds z) else d
  have hG (z : E × ℝ) : z ∈ {z | g z = c} ↔ flattenEnds z ∈ Z := by
    have hIcc : (flattenEnds z).2 ∈ Icc (0 : ℝ) 1 := Real.smoothTransition.mem_Icc _
    have hfst : (flattenEnds z).1 = z.1 := rfl
    by_cases hzU : z.1 ∈ U
    · simp [g, hmem, hzU, hIcc, hfst]
    · simp [g, hmem, hzU, hd _ hzU, hfst]
  have hgf {z : E × ℝ} (hz : z ∈ {z | g z = c}) : g =ᶠ[𝓝 z] f ∘ flattenEnds := by
    filter_upwards [(hU.preimage continuous_fst).mem_nhds ((hmem _).1 ((hG z).1 hz)).1] with w hw
    exact ite_eq_left hw
  have hbij {z : E × ℝ} (hz : z ∈ {z | g z = c}) (ht : z.2 ≤ 0 ∨ 1 ≤ z.2) :
      Bijective (D (flattenEnds z)) :=
    ht.elim (fun ht ↦ h0 _ ((hG z).1 hz) (Real.smoothTransition.zero_of_nonpos ht))
      fun ht ↦ h1 _ ((hG z).1 hz) (Real.smoothTransition.one_of_one_le ht)
  have hφ : Continuous fun z : {z | g z = c} ↦ (⟨flattenEnds z, (hG z).1 z.property⟩ : Z) :=
    (continuous_flattenEnds.comp continuous_subtypeVal).subtype_mk _
  have key := finsum_detLineSign_eq_of_isProperMap (f := g) (c := c)
    (D := fun z ↦ D (flattenEnds z))
    (P := fun z ↦ deriv Real.smoothTransition z.2 • P (flattenEnds z))
    (fun z hz ↦ (hasStrictFDerivAt_comp_flattenEnds (hf _ ((hG z).1 hz))).congr_of_eventuallyEq
      (hgf hz).symm)
    (fun z hz ↦ hFred _ ((hG z).1 hz)) (fun z hz ↦ hindex _ ((hG z).1 hz))
    (fun z hz ↦ surjective_coprod_deriv_smoothTransition_smul (hsurj _ ((hG z).1 hz))
      fun ht ↦ (hbij hz ht).surjective)
    (fun z hz ↦ (ContDiffAt.comp z (hsmooth _ ((hG z).1 hz)) (contDiffAt_fst.prodMk
      (Real.smoothTransition.contDiffAt.comp z contDiffAt_snd))).congr_of_eventuallyEq (hgf hz))
    (o.comp hφ) (isProperMap_snd_of_flattenEnds hcompact hG) (a := 0) (b := 1)
    (fun z hz ht ↦ hbij hz (.inl ht.le)) (fun z hz ht ↦ hbij hz (.inr ht.ge))
  simp only [DetLineFamilyOrientation.comp_apply] at key
  rwa [finsum_flattenEnds hG Real.smoothTransition.zero fun z ↦ ((o z).detLineSign : ℤ),
    finsum_flattenEnds hG Real.smoothTransition.one fun z ↦ ((o z).detLineSign : ℤ)] at key

end TauCeti
