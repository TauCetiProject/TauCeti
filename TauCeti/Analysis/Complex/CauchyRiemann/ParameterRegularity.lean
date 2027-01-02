/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Calculus.ContinuousMap.CompactFamily
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Uncurry
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.MixedPartial
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Bootstrap
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Compactness.Uniform
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Joint regularity of families of pseudoholomorphic curves

Let `J p x` be a family of complex structures on a finite-dimensional real vector space `V`,
depending on a point `x ∈ V` and on a parameter `p` in a finite-dimensional space `P`, and let
`u p : Ω → V` be solutions of the Cauchy–Riemann equation `∂ₜu = J p (u) ∂ₛu` on an open set
`Ω ⊆ ℂ`. Families of solutions produced by the implicit function theorem in a space of `C^{1,α}`
maps depend smoothly on the parameter as elements of that space, which bounds only one derivative in
the point `z ∈ Ω`. This file shows that ellipticity gives the others: if `J` is of class `C^(n+1)`
in `(p, x)` and `p ↦ u p` is `C^n` with values in the `C¹` maps, uniformly on compact subsets of
`Ω`, then `(p, z) ↦ u p z` is of class `C^n`
(`TauCeti.contDiffOn_uncurry_of_fderiv_apply_I_eq`). The regularity in `p` has to be assumed, since
a family of constant curves depends arbitrarily on `p`.

## Proof

Regarding `p` as a component of the target, one may assume that `J` does not depend on `p`. On
`V × V` the structure `J` induces the structure `(a, b) ↦ (J(x) a, J(x) b + (DJ(x) v) a)` at
`(x, v)`, which has one derivative less, and derivatives of `J`-holomorphic curves are holomorphic
for it: both `(u, D_p u q)`, for a direction `q` of the parameters, and `(u, D_z u v)`, for a
direction `v ∈ ℂ`, solve its Cauchy–Riemann equation. The first is a `C^(n-1)` family with
parameters `(p, q)`. For the second to be a `C^n` family with values in the `C¹` maps, the second
derivatives `D_z² u` have to form a `C^n` family. For `n = 0` this is the compactness theorem for
the Cauchy–Riemann equation: solutions which converge in `C¹` converge in `C²`. The general case
follows by induction on `n`, applied to `(u, D_p u q)`, because
`D_p (D_z² u) = D_z² (D_p u)`. The theorem then follows by induction on `n`, applied to the two
partial derivatives of `(p, z) ↦ u p z`.

## Main results

* `TauCeti.contDiffOn_uncurry_of_fderiv_apply_I_eq`: a family of pseudoholomorphic curves which is
  `C^n` in the parameter, with values in the `C¹` maps, is jointly `C^n` in the parameter and the
  point.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Appendix B.4 (elliptic regularity and compactness).
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, for the use of smooth families of discs.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff ENNReal

namespace TauCeti

universe u v

/-! ### The induced structure on the tangent bundle -/

section Structure

variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `J` is a `C^ℓ` field of complex structures on the open set `W`. -/
private structure IsStructure (J : V → V →L[ℝ] V) (W : Set V) (ℓ : ℕ) : Prop where
  isOpen : IsOpen W
  contDiffOn : ContDiffOn ℝ ℓ J W
  apply_apply : ∀ x ∈ W, ∀ v, J x (J x v) = -v

/-- The structure `(a, b) ↦ (J(x) a, J(x) b + (DJ(x) v) a)` on `V × V` at `(x, v)`, for which the
derivatives of families of `J`-holomorphic curves are holomorphic. -/
private noncomputable def tangentStructure (J : V → V →L[ℝ] V) (x : V × V) :
    V × V →L[ℝ] V × V :=
  (J x.1 ∘L .fst ℝ V V).prod
    (J x.1 ∘L .snd ℝ V V + fderiv ℝ J x.1 x.2 ∘L .fst ℝ V V)

private theorem tangentStructure_apply (J : V → V →L[ℝ] V) (x w : V × V) :
    tangentStructure J x w = (J x.1 w.1, J x.1 w.2 + fderiv ℝ J x.1 x.2 w.1) := rfl

private theorem IsStructure.of_le {J : V → V →L[ℝ] V} {W : Set V} {ℓ m : ℕ}
    (h : IsStructure J W ℓ) (hm : m ≤ ℓ) : IsStructure J W m :=
  ⟨h.isOpen, h.contDiffOn.of_le (by exact_mod_cast hm), h.apply_apply⟩

private theorem IsStructure.hasFDerivAt {J : V → V →L[ℝ] V} {W : Set V} {ℓ : ℕ}
    (h : IsStructure J W (ℓ + 1)) {x : V} (hx : x ∈ W) : HasFDerivAt J (fderiv ℝ J x) x :=
  ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt

private theorem IsStructure.tangentStructure {J : V → V →L[ℝ] V} {W : Set V} {ℓ : ℕ}
    (h : IsStructure J W (ℓ + 1)) :
    IsStructure (tangentStructure J) (W ×ˢ (univ : Set V)) ℓ := by
  refine ⟨h.isOpen.prod isOpen_univ, ?_, ?_⟩
  · have hfst : MapsTo Prod.fst (W ×ˢ (univ : Set V)) W := fun x hx ↦ hx.1
    have hJ : ContDiffOn ℝ ℓ (fun x : V × V ↦ J x.1) (W ×ˢ univ) :=
      (h.contDiffOn.of_le (by exact_mod_cast ℓ.le_succ)).comp contDiffOn_fst hfst
    have hD : ContDiffOn ℝ ℓ (fun x : V × V ↦ fderiv ℝ J x.1 x.2) (W ×ˢ univ) :=
      ((h.contDiffOn.fderiv_of_isOpen (m := ℓ) h.isOpen (by simp)).comp contDiffOn_fst
        hfst).clm_apply contDiffOn_snd
    have h1 := hJ.clm_comp (contDiffOn_const (c := ContinuousLinearMap.fst ℝ V V))
    have h2 := (hJ.clm_comp (contDiffOn_const (c := ContinuousLinearMap.snd ℝ V V))).add
      (hD.clm_comp (contDiffOn_const (c := ContinuousLinearMap.fst ℝ V V)))
    exact (ContinuousLinearMap.prodₗᵢ ℝ : ((V × V →L[ℝ] V) × (V × V →L[ℝ] V)) ≃ₗᵢ[ℝ]
      (V × V →L[ℝ] V × V)).contDiff.comp_contDiffOn (h1.prodMk h2)
  · rintro ⟨x, y⟩ ⟨hx, -⟩ ⟨a, b⟩
    -- Differentiating `J² = -1` in the direction `y`: `DJ(y) J + J DJ(y) = 0`.
    have hkey : fderiv ℝ J x y (J x a) + J x (fderiv ℝ J x y a) = 0 := by
      rw [fderiv_apply_apply_eq_neg_of_eventually_sq
        ((h.isOpen.eventually_mem hx).mono fun z hz ↦ h.apply_apply z hz), neg_add_cancel]
    simp only [tangentStructure_apply, h.apply_apply x hx, map_add, Prod.neg_mk, Prod.mk.injEq,
      true_and]
    rw [add_assoc, add_comm (J x _), hkey, add_zero]

end Structure

/-! ### Families of holomorphic curves -/

section Family

variable {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `u` is a family of solutions of `∂ₜu = J(u) ∂ₛu` on `Ω` with values in `W` which, together with
its derivatives, is `C^n` in the parameter, uniformly on compact subsets of `Ω`. -/
private structure IsCurveFamily (J : V → V →L[ℝ] V) (W : Set V) (n : ℕ) (u : P → ℂ → V) (S : Set P)
    (Ω : Set ℂ) : Prop where
  mapsTo : ∀ p ∈ S, MapsTo (u p) Ω W
  contDiffOn : ∀ p ∈ S, ContDiffOn ℝ 1 (u p) Ω
  fderiv_apply_I : ∀ p ∈ S, ∀ z ∈ Ω, fderiv ℝ (u p) z I = J (u p z) (fderiv ℝ (u p) z 1)
  family : ContDiffOnCompacts ℝ n u S Ω
  family_fderiv : ContDiffOnCompacts ℝ n (fun p z ↦ fderiv ℝ (u p) z) S Ω

variable {J : V → V →L[ℝ] V} {W : Set V} {n : ℕ} {u : P → ℂ → V} {S : Set P} {Ω : Set ℂ}

private theorem IsCurveFamily.of_le {m : ℕ} (h : IsCurveFamily J W n u S Ω) (hm : m ≤ n) :
    IsCurveFamily J W m u S Ω :=
  ⟨h.mapsTo, h.contDiffOn, h.fderiv_apply_I, h.family.of_le (by exact_mod_cast hm),
    h.family_fderiv.of_le (by exact_mod_cast hm)⟩

private theorem IsCurveFamily.hasFDerivAt (h : IsCurveFamily J W n u S Ω) (hΩ : IsOpen Ω) {p : P}
    (hp : p ∈ S) {z : ℂ} (hz : z ∈ Ω) : HasFDerivAt (u p) (fderiv ℝ (u p) z) z :=
  (((h.contDiffOn p hp).contDiffAt (hΩ.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt

/-- A family of `C¹` maps with given derivatives is a family of holomorphic curves if the
derivatives solve the equation and form a `C^n` family. -/
private theorem isCurveFamily_of_hasFDerivAt (hΩ : IsOpen Ω) {D : P → ℂ → ℂ →L[ℝ] V}
    (hW : ∀ p ∈ S, MapsTo (u p) Ω W) (hD : ∀ p ∈ S, ∀ z ∈ Ω, HasFDerivAt (u p) (D p z) z)
    (hI : ∀ p ∈ S, ∀ z ∈ Ω, D p z I = J (u p z) (D p z 1)) (hu : ContDiffOnCompacts ℝ n u S Ω)
    (hDf : ContDiffOnCompacts ℝ n D S Ω) : IsCurveFamily J W n u S Ω := by
  refine ⟨hW, fun p hp ↦ ?_, fun p hp z hz ↦ ?_, hu,
    hDf.congr fun p hp z hz ↦ (hD p hp z hz).fderiv⟩
  · refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hΩ).2
      ⟨fun z hz ↦ (hD p hp z hz).differentiableAt.differentiableWithinAt, by simp,
        contDiffOn_zero.2 ?_⟩
    exact ((hDf.continuousOn_uncurry hΩ).comp (f := fun z ↦ (p, z)) (by fun_prop)
      fun z hz ↦ ⟨hp, hz⟩).congr fun z hz ↦ (hD p hp z hz).fderiv
  · rw [(hD p hp z hz).fderiv]
    exact hI p hp z hz

section Param

variable [FiniteDimensional ℝ P]

/-- The parameter derivatives of a family of curves are differentiable in the point, and the two
mixed derivatives agree. -/
private theorem IsCurveFamily.hasFDerivAt_fderiv_param (h : IsCurveFamily J W (n + 1) u S Ω)
    (hS : IsOpen S) (hΩ : IsOpen Ω) {p : P} (hp : p ∈ S) {z : ℂ} (hz : z ∈ Ω) :
    HasFDerivAt (fun ζ ↦ fderiv ℝ (u · ζ) p) (fderiv ℝ (fun p ↦ fderiv ℝ (u p) z) p).flip z := by
  obtain ⟨-, hd, -⟩ := (contDiffOnCompacts_succ_iff (n := n) hS hΩ).1 (by exact_mod_cast h.family)
  obtain ⟨-, hdD, hDf⟩ :=
    (contDiffOnCompacts_succ_iff (n := n) hS hΩ).1 (by exact_mod_cast h.family_fderiv)
  have hmem : ∀ᶠ x in 𝓝 (p, z), x ∈ S ×ˢ Ω := (hS.prod hΩ).mem_nhds ⟨hp, hz⟩
  exact hasFDerivAt_fderiv_flip_of_continuousAt (u := u) (g := fun p z ↦ fderiv ℝ (u p) z)
    (w := fun p z ↦ fderiv ℝ (fun p ↦ fderiv ℝ (u p) z) p)
    ((hΩ.eventually_mem hz).mono fun ζ hζ ↦ (hd p hp ζ hζ).hasFDerivAt)
    (hmem.mono fun x hx ↦ h.hasFDerivAt hΩ hx.1 hx.2)
    (hmem.mono fun x hx ↦ (hdD _ hx.1 _ hx.2).hasFDerivAt)
    ((hDf.continuousOn_uncurry hΩ).continuousAt ((hS.prod hΩ).mem_nhds ⟨hp, hz⟩))

/-- **Parameter derivatives of holomorphic curves are holomorphic.** The curves `u p`, together with
their derivatives in the parameter in the direction `q`, form a family of holomorphic curves for the
structure induced on `V × V`, with parameters `(p, q)` and one derivative less. -/
private theorem IsCurveFamily.paramTangent (h : IsCurveFamily J W (n + 1) u S Ω)
    (hJ : IsStructure J W 1) (hS : IsOpen S) (hΩ : IsOpen Ω) :
    IsCurveFamily (tangentStructure J) (W ×ˢ univ) n
      (fun (q : P × P) z ↦ (u q.1 z, fderiv ℝ (u · z) q.1 q.2)) (S ×ˢ univ) Ω := by
  obtain ⟨-, hd, hf⟩ := (contDiffOnCompacts_succ_iff (n := n) hS hΩ).1 (by exact_mod_cast h.family)
  obtain ⟨-, hdD, hDf⟩ :=
    (contDiffOnCompacts_succ_iff (n := n) hS hΩ).1 (by exact_mod_cast h.family_fderiv)
  have hn := h.of_le n.le_succ
  have hfst : MapsTo Prod.fst (S ×ˢ (univ : Set P)) S := fun q hq ↦ hq.1
  refine isCurveFamily_of_hasFDerivAt hΩ (D := fun q z ↦ (fderiv ℝ (u q.1) z).prod
    (fderiv ℝ (fun p ↦ fderiv ℝ (u p) z) q.1 q.2)) (fun q hq z hz ↦ ⟨h.mapsTo _ hq.1 hz, trivial⟩)
    (fun q hq z hz ↦ ?_) (fun q hq z hz ↦ ?_) ?_ ?_
  · refine (h.hasFDerivAt hΩ hq.1 hz).prodMk (((h.hasFDerivAt_fderiv_param hS hΩ hq.1
      hz).clm_apply (hasFDerivAt_const q.2 z)).congr_fderiv ?_)
    ext s
    simp
  · -- Differentiate the equation in the parameter.
    have hx := h.mapsTo _ hq.1 hz
    have h1 := (hdD q.1 hq.1 z hz).hasFDerivAt.clm_apply (hasFDerivAt_const I q.1)
    have h2 := ((hJ.hasFDerivAt (ℓ := 0) hx).comp q.1 (hd q.1 hq.1 z hz).hasFDerivAt).clm_apply
      ((hdD q.1 hq.1 z hz).hasFDerivAt.clm_apply (hasFDerivAt_const 1 q.1))
    have h12 := congrArg (fun L : P →L[ℝ] V ↦ L q.2) (h1.unique (h2.congr_of_eventuallyEq
      ((hS.eventually_mem hq.1).mono fun p hp ↦ h.fderiv_apply_I p hp z hz)))
    refine Prod.ext (h.fderiv_apply_I _ hq.1 z hz) ?_
    simpa [tangentStructure_apply] using h12
  · exact (hn.family.comp contDiffOn_fst hfst).prodMk hf.clm_apply_snd
  · exact ((hn.family_fderiv.comp contDiffOn_fst hfst).prodMk
      hDf.clm_apply_snd).continuousLinearMap_comp
      (ContinuousLinearMap.prodₗᵢ ℝ : ((ℂ →L[ℝ] V) × (ℂ →L[ℝ] V)) ≃ₗᵢ[ℝ]
        (ℂ →L[ℝ] V × V)).toContinuousLinearEquiv.toContinuousLinearMap

end Param

variable [FiniteDimensional ℝ V]

/-- The curves of a family are as regular as the structure. -/
private theorem IsCurveFamily.contDiffOn_of_isStructure {ℓ : ℕ} (h : IsCurveFamily J W n u S Ω)
    (hJ : IsStructure J W ℓ) (hΩ : IsOpen Ω) {p : P} (hp : p ∈ S) : ContDiffOn ℝ ℓ (u p) Ω :=
  contDiffOn_of_fderiv_apply_I_eq (ℓ := ℓ) hΩ hJ.isOpen hJ.contDiffOn (h.contDiffOn p hp)
    (h.mapsTo p hp) (fun _ hz ↦ hJ.apply_apply _ (h.mapsTo p hp hz)) (h.fderiv_apply_I p hp)

/-- **Elliptic regularity for sequences.** Let `w k` be `C¹` solutions of `∂ₜw = J(w) ∂ₛw` on `D`
with values in one compact subset of `W` and bounded derivatives. If they converge locally uniformly
on `D`, then so do their second derivatives. -/
private theorem IsStructure.tendstoLocallyUniformlyOn_iteratedFDeriv_two
    (hJ : IsStructure J W 2) {D : Opens ℂ} {K : Set V} (hK : IsCompact K) (hKW : K ⊆ W)
    {w : ℕ → ℂ → V} {w₀ : ℂ → V} (hw : ∀ k, ContDiffOn ℝ 1 (w k) D) (hwK : ∀ k, MapsTo (w k) D K)
    (hCR : ∀ k, ∀ z ∈ D, fderiv ℝ (w k) z I = J (w k z) (fderiv ℝ (w k) z 1)) {C : ℝ}
    (hC : ∀ k, ∀ z ∈ D, ‖fderiv ℝ (w k) z‖ ≤ C) (hlim : TendstoLocallyUniformlyOn w w₀ atTop D) :
    ContDiffOn ℝ 2 w₀ D ∧
      TendstoLocallyUniformlyOn (fun k ↦ iteratedFDeriv ℝ 2 (w k)) (iteratedFDeriv ℝ 2 w₀)
        atTop D := by
  -- On `K` the structure `J` agrees with a field `J'` which is `C²` on all of `V`.
  obtain ⟨J', hJ', -, -, hJJ'⟩ := ContDiffOn.exists_contDiff_eventuallyEq_on_isClosed
    (n := (2 : ℕ)) hJ.contDiffOn hK.isClosed hJ.isOpen hKW
  have hval (k : ℕ) {z : ℂ} (hz : z ∈ D) : J' (w k z) = J (w k z) := (hJJ' _ (hwK k hz)).eq_of_nhds
  have hsq (k : ℕ) {z : ℂ} (hz : z ∈ D) (v : V) : J (w k z) (J (w k z) v) = -v :=
    hJ.apply_apply _ (hKW (hwK k hz)) v
  obtain ⟨-, hv, -, hconv⟩ :=
    forall_le_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_of_tendstoLocallyUniformlyOn
      (Ω := D) (p := 3) (by norm_num) (by norm_num) (ℓ := 2) one_le_two
      (J := fun _ _ ↦ J') (η := fun _ _ _ ↦ 0) (J₀ := fun _ ↦ J') (η₀ := fun _ _ ↦ 0)
      (fun _ ↦ hJ'.comp contDiff_snd) (fun _ ↦ contDiff_const)
      (fun _ _ ↦ tendstoLocallyUniformly_const _) (fun _ _ ↦ tendstoLocallyUniformly_const _)
      (fun k ↦ ae_restrict_of_forall_mem D.isOpen.measurableSet fun z hz ↦
        ContinuousLinearMap.ext fun v ↦ by simpa [hval k hz] using hsq k hz v)
      (fun k ↦ isWeakCauchyRiemannOn_of_contDiffOn (hw k) fun z hz ↦ by
        rw [hval k hz, hCR k z hz, hsq k hz, add_neg_cancel])
      (fun Q hQ _ ↦ ⟨K, hK, fun k ↦ (hwK k).mono_left hQ⟩)
      (exists_forall_hasWeakFDerivOn_eLpNorm_le_of_norm_fderiv_le hw fun Q hQ _ ↦
        ⟨C, fun k z hz ↦ hC k z (hQ hz)⟩)
      hlim
  exact ⟨by exact_mod_cast hv, hconv 2 (by simp)⟩

/-- **Elliptic regularity for continuous families.** The second derivatives of a family of
holomorphic curves which is continuous in `C¹`, uniformly on compact sets, are jointly
continuous. -/
private theorem IsCurveFamily.continuousOn_iteratedFDeriv_two (h : IsCurveFamily J W 0 u S Ω)
    (hJ : IsStructure J W 2) (hΩ : IsOpen Ω) :
    ContinuousOn (fun x : P × ℂ ↦ iteratedFDeriv ℝ 2 (u x.1) x.2) (S ×ˢ Ω) := by
  have hu := h.family.continuousOn_uncurry hΩ
  have hdu := h.family_fderiv.continuousOn_uncurry hΩ
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro x x₀ hx
  have hxp : Tendsto (fun k ↦ (x k).val.1) atTop (𝓝 x₀.val.1) :=
    ((continuous_fst.comp continuous_subtypeVal).tendsto x₀).comp hx
  have hxz : Tendsto (fun k ↦ (x k).val.2) atTop (𝓝 x₀.val.2) :=
    ((continuous_snd.comp continuous_subtypeVal).tendsto x₀).comp hx
  -- On a small disc `D` about `z₀` the curves `u (p k)` take values in one compact subset of `W`.
  obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds x₀.property.2)
  set D : Opens ℂ := ⟨ball x₀.val.2 r, isOpen_ball⟩
  have hDB : (D : Set ℂ) ⊆ closedBall x₀.val.2 r := ball_subset_closedBall
  have hDΩ : (D : Set ℂ) ⊆ Ω := hDB.trans hrΩ
  set A : Set P := insert x₀.val.1 (range fun k ↦ (x k).val.1)
  have hAS : A ⊆ S := insert_subset x₀.property.1 (range_subset_iff.2 fun k ↦ (x k).property.1)
  have hAk (k : ℕ) : (x k).val.1 ∈ A := mem_insert_of_mem _ (mem_range_self k)
  have hAc := hxp.isCompact_insert_range.prod (isCompact_closedBall x₀.val.2 r)
  have hKW : uncurry u '' (A ×ˢ closedBall x₀.val.2 r) ⊆ W := by
    rintro _ ⟨q, hq, rfl⟩
    exact h.mapsTo _ (hAS hq.1) (hrΩ hq.2)
  obtain ⟨C, hC⟩ := hAc.exists_bound_of_continuousOn (hdu.mono (prod_mono hAS hrΩ))
  have hlim : TendstoLocallyUniformlyOn (fun k ↦ u (x k).val.1) (u x₀.val.1) atTop D := by
    refine (D.isOpen.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn
      ((h.contDiffOn _ x₀.property.1).continuousOn.mono hDΩ)).2 fun z hz ↦ ?_
    refine (hu (x₀.val.1, z) ⟨x₀.property.1, hDΩ hz⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨(hxp.comp tendsto_fst).prodMk_nhds tendsto_snd, ?_⟩)
    filter_upwards [prod_mem_prod univ_mem (D.isOpen.mem_nhds hz)] with q hq
    exact ⟨(x q.1).property.1, hDΩ hq.2⟩
  obtain ⟨hv, hconv⟩ := hJ.tendstoLocallyUniformlyOn_iteratedFDeriv_two
    (hAc.image_of_continuousOn (hu.mono (prod_mono hAS hrΩ))) hKW
    (fun k ↦ (h.contDiffOn _ (x k).property.1).mono hDΩ)
    (fun k z hz ↦ mem_image_of_mem (uncurry u) (mk_mem_prod (hAk k) (hDB hz)))
    (fun k z hz ↦ h.fderiv_apply_I _ (x k).property.1 z (hDΩ hz))
    (fun k z hz ↦ hC ((x k).val.1, z) ⟨hAk k, hDB hz⟩) hlim
  have hc : ContinuousOn (iteratedFDeriv ℝ 2 (u x₀.val.1)) D :=
    ContinuousOn.continuousOn_iteratedFDeriv hv D.isOpen (by norm_num)
  have hjoint := (D.isOpen.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn hc).1 hconv
    x₀.val.2 (mem_ball_self hr)
  exact Tendsto.comp (g := fun q : ℕ × ℂ ↦ iteratedFDeriv ℝ 2 (u (x q.1).val.1) q.2)
    (f := fun k ↦ (k, (x k).val.2)) hjoint (tendsto_id.prodMk hxz)

/-- **Derivatives of holomorphic curves are holomorphic.** The curves `u p`, together with their
derivatives in a direction `v` of the plane, form a family of holomorphic curves for the structure
induced on `V × V`, if the second derivatives form a `C^n` family. -/
private theorem IsCurveFamily.pointTangent (h : IsCurveFamily J W n u S Ω)
    (hJ : IsStructure J W 2) (hΩ : IsOpen Ω) (v : ℂ)
    (h2 : ContDiffOnCompacts ℝ n (fun p z ↦ fderiv ℝ (fun ζ ↦ fderiv ℝ (u p) ζ v) z) S Ω) :
    IsCurveFamily (tangentStructure J) (W ×ˢ univ) n
      (fun p z ↦ (u p z, fderiv ℝ (u p) z v)) S Ω := by
  have hD {p : P} (hp : p ∈ S) {z : ℂ} (hz : z ∈ Ω) :
      HasFDerivAt (fderiv ℝ (u p)) (fderiv ℝ (fderiv ℝ (u p)) z) z :=
    ((((h.contDiffOn_of_isStructure hJ hΩ hp).fderiv_of_isOpen (m := 1) hΩ (by norm_num)
      ).contDiffAt (hΩ.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
  have hDv (w : ℂ) {p : P} (hp : p ∈ S) {z : ℂ} (hz : z ∈ Ω) :=
    (hD hp hz).clm_apply (hasFDerivAt_const w z)
  refine isCurveFamily_of_hasFDerivAt hΩ (D := fun p z ↦ (fderiv ℝ (u p) z).prod
    (fderiv ℝ (fun ζ ↦ fderiv ℝ (u p) ζ v) z)) (fun p hp z hz ↦ ⟨h.mapsTo _ hp hz, trivial⟩)
    (fun p hp z hz ↦ (h.hasFDerivAt hΩ hp hz).prodMk (hDv v hp hz).differentiableAt.hasFDerivAt)
    (fun p hp z hz ↦ ?_) (h.family.prodMk (h.family_fderiv.continuousLinearMap_comp (.apply ℝ V v)))
    ((h.family_fderiv.prodMk h2).continuousLinearMap_comp
      (ContinuousLinearMap.prodₗᵢ ℝ : ((ℂ →L[ℝ] V) × (ℂ →L[ℝ] V)) ≃ₗᵢ[ℝ]
        (ℂ →L[ℝ] V × V)).toContinuousLinearEquiv.toContinuousLinearMap)
  -- Differentiate the equation in the direction `v` and use the symmetry of second derivatives.
  have hx := h.mapsTo _ hp hz
  have hsymm : IsSymmSndFDerivAt ℝ (u p) z :=
    ((h.contDiffOn_of_isStructure hJ hΩ hp).contDiffAt (hΩ.mem_nhds hz)).isSymmSndFDerivAt
      (by simp)
  have h2' := ((hJ.hasFDerivAt (ℓ := 1) hx).comp z (h.hasFDerivAt hΩ hp hz)).clm_apply
    (hDv 1 hp hz)
  have h12 := congrArg (fun L : ℂ →L[ℝ] V ↦ L v) ((hDv I hp hz).unique (h2'.congr_of_eventuallyEq
    ((hΩ.eventually_mem hz).mono fun ζ hζ ↦ h.fderiv_apply_I p hp ζ hζ)))
  refine Prod.ext (h.fderiv_apply_I _ hp z hz) ?_
  have hfd := (hDv v hp hz).fderiv
  rw [ContinuousLinearMap.prod_apply, hfd]
  simpa [tangentStructure_apply, hfd, hsymm.eq I v, hsymm.eq 1 v] using h12

/-- For a family of curves and a direction `v` of the plane, the mixed derivatives `D_p D_v u` are
differentiable in the point, and their derivatives are components of the second derivatives of the
curves `(u, D_p u)` for the induced structure. -/
private theorem IsCurveFamily.hasFDerivAt_fderiv_param_apply [FiniteDimensional ℝ P]
    (h : IsCurveFamily J W (n + 1) u S Ω) (hJ : IsStructure J W 3) (hS : IsOpen S) (hΩ : IsOpen Ω)
    (v : ℂ) {p : P} (hp : p ∈ S) {z : ℂ} (hz : z ∈ Ω) :
    HasFDerivAt (fun ζ ↦ fderiv ℝ (fun p ↦ fderiv ℝ (u p) ζ v) p)
      (fderiv ℝ (fun ζ ↦ fderiv ℝ (fun p ↦ fderiv ℝ (u p) ζ v) p) z) z ∧
    ∀ q, (fderiv ℝ (fun ζ ↦ fderiv ℝ (fun p ↦ fderiv ℝ (u p) ζ v) p) z).flip q =
      .snd ℝ V V ∘L fderiv ℝ (fun ζ ↦ fderiv ℝ (fun z ↦ (u p z, fderiv ℝ (u · z) p q)) ζ v) z := by
  obtain ⟨-, hdD, -⟩ :=
    (contDiffOnCompacts_succ_iff (n := n) hS hΩ).1 (by exact_mod_cast h.family_fderiv)
  have ht := h.paramTangent (hJ.of_le (by norm_num)) hS hΩ
  -- `ζ ↦ D_p D_v u(ζ) q` is the second component of `D_v (u, D_p u q)`, which is `C¹`.
  have hsnd (q : P) {ζ : ℂ} (hζ : ζ ∈ Ω) : fderiv ℝ (fun p ↦ fderiv ℝ (u p) ζ v) p q =
      (fderiv ℝ (fun z ↦ (u p z, fderiv ℝ (u · z) p q)) ζ v).2 := by
    have h1 := (h.hasFDerivAt hΩ hp hζ).prodMk
      ((h.hasFDerivAt_fderiv_param hS hΩ hp hζ).clm_apply (hasFDerivAt_const q ζ))
    rw [((hdD p hp ζ hζ).hasFDerivAt.clm_apply (hasFDerivAt_const v p)).fderiv, h1.fderiv]
    simp
  have hcurve (q : P) : ContDiffOn ℝ 1
      (fun ζ ↦ fderiv ℝ (fun z ↦ (u p z, fderiv ℝ (u · z) p q)) ζ v) Ω :=
    ((ht.contDiffOn_of_isStructure (ℓ := 2) hJ.tangentStructure hΩ
      (p := (p, q)) ⟨hp, trivial⟩).fderiv_of_isOpen (m := 1) hΩ (by norm_num)).clm_apply
        contDiffOn_const
  have hm := (((contDiffOn_clm_apply.2 fun q ↦ (contDiff_snd.comp_contDiffOn (hcurve q)).congr
    fun ζ hζ ↦ hsnd q hζ).contDiffAt (hΩ.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
  refine ⟨hm, fun q ↦ ?_⟩
  have h1 := hm.clm_apply (hasFDerivAt_const q z)
  have h2 := (ContinuousLinearMap.snd ℝ V V).hasFDerivAt.comp z
    (((hcurve q).contDiffAt (hΩ.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
  have h12 := h1.unique (h2.congr_of_eventuallyEq
    ((hΩ.eventually_mem hz).mono fun ζ hζ ↦ hsnd q hζ))
  simpa using h12

/-- The second derivatives of a `C^(n+1)` family of curves form a `C^(n+1)` family, if those of the
curves `(u, D_p u)` for the induced structure form a `C^n` family. -/
private theorem IsCurveFamily.contDiffOnCompacts_succ_fderiv_fderiv [FiniteDimensional ℝ P]
    (h : IsCurveFamily J W (n + 1) u S Ω) (hJ : IsStructure J W 3) (hS : IsOpen S) (hΩ : IsOpen Ω)
    (v : ℂ) (ht : ContDiffOnCompacts ℝ n (fun (q : P × P) z ↦ fderiv ℝ (fun ζ ↦
      fderiv ℝ (fun z ↦ (u q.1 z, fderiv ℝ (u · z) q.1 q.2)) ζ v) z) (S ×ˢ univ) Ω) :
    ContDiffOnCompacts ℝ (n + 1) (fun p z ↦ fderiv ℝ (fun ζ ↦ fderiv ℝ (u p) ζ v) z) S Ω := by
  obtain ⟨-, hdD, -⟩ :=
    (contDiffOnCompacts_succ_iff (n := n) hS hΩ).1 (by exact_mod_cast h.family_fderiv)
  set m : P → ℂ → P →L[ℝ] V := fun p ζ ↦ fderiv ℝ (fun p ↦ fderiv ℝ (u p) ζ v) p
  have hm {p : P} (hp : p ∈ S) {z : ℂ} (hz : z ∈ Ω) :=
    h.hasFDerivAt_fderiv_param_apply hJ hS hΩ v hp hz
  have hmf : ContDiffOnCompacts ℝ n (fun p z ↦ (fderiv ℝ (m p) z).flip) S Ω :=
    contDiffOnCompacts_clm_apply.2 fun q ↦
      ((ht.continuousLinearMap_comp (ContinuousLinearMap.compL ℝ ℂ (V × V) V (.snd ℝ V V))).comp
        (φ := fun p ↦ (p, q)) (S' := S) (by fun_prop) fun p hp ↦ ⟨hp, trivial⟩).congr
          fun p hp z hz ↦ (hm hp hz).2 q
  have hu {p : P} (hp : p ∈ S) : ContDiffOn ℝ 1 (fun ζ ↦ fderiv ℝ (u p) ζ v) Ω :=
    ((h.contDiffOn_of_isStructure (hJ.of_le (Nat.le_succ 2)) hΩ hp).fderiv_of_isOpen (m := 1) hΩ
      (by norm_num)).clm_apply contDiffOn_const
  -- The derivative in the parameter of `D_z D_v u` is `D_z D_p D_v u`, with arguments exchanged.
  have hflip {p : P} (hp : p ∈ S) {z : ℂ} (hz : z ∈ Ω) :
      HasFDerivAt (fun p ↦ fderiv ℝ (fun ζ ↦ fderiv ℝ (u p) ζ v) z) (fderiv ℝ (m p) z).flip p := by
    have hmem : ∀ᶠ x in 𝓝 (z, p), x ∈ Ω ×ˢ S := (hΩ.prod hS).mem_nhds ⟨hz, hp⟩
    refine hasFDerivAt_fderiv_flip_of_continuousAt (u := fun ζ p ↦ fderiv ℝ (u p) ζ v)
      (g := fun ζ p ↦ m p ζ) (w := fun ζ p ↦ fderiv ℝ (m p) ζ)
      ((hS.eventually_mem hp).mono fun p' hp' ↦ (((hu hp').contDiffAt
        (hΩ.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt)
      (hmem.mono fun x hx ↦
        ((hdD x.2 hx.2 x.1 hx.1).clm_apply (differentiableAt_const v)).hasFDerivAt)
      (hmem.mono fun x hx ↦ (hm hx.2 hx.1).1) ?_
    have hc : ContinuousAt (uncurry fun p z ↦ (fderiv ℝ (m p) z).flip) (p, z) :=
      (hmf.continuousOn_uncurry hΩ).continuousAt ((hS.prod hΩ).mem_nhds ⟨hp, hz⟩)
    exact ((ContinuousLinearMap.flipₗᵢ ℝ P ℂ V).continuous.continuousAt.comp hc).comp_of_eq
      (f := fun x : ℂ × P ↦ (x.2, x.1)) (by fun_prop) rfl
  exact (contDiffOnCompacts_succ_iff (n := n) hS hΩ).2
    ⟨fun p hp ↦ (hu hp).continuousOn_fderiv_of_isOpen hΩ le_rfl,
      fun p hp z hz ↦ (hflip hp hz).differentiableAt,
      hmf.congr fun p hp z hz ↦ (hflip hp hz).fderiv⟩

end Family

/-- **Second derivatives in the point cost no derivative in the parameter.** For a structure of
class `C^(n+2)`, the second derivatives of a `C^n` family of holomorphic curves form a `C^n`
family. -/
private theorem contDiffOnCompacts_fderiv_fderiv (n : ℕ) :
    ∀ {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      {J : V → V →L[ℝ] V} {W : Set V} {u : P → ℂ → V} {S : Set P} {Ω : Set ℂ},
      IsCurveFamily J W n u S Ω → IsStructure J W (n + 2) → IsOpen S → IsOpen Ω → ∀ v : ℂ,
      ContDiffOnCompacts ℝ n (fun p z ↦ fderiv ℝ (fun ζ ↦ fderiv ℝ (u p) ζ v) z) S Ω := by
  induction n with
  | zero =>
    intro P _ _ _ V _ _ _ J W u S Ω h hJ _ hΩ v
    have hc := h.continuousOn_iteratedFDeriv_two hJ hΩ
    refine contDiffOnCompacts_clm_apply.2 fun w ↦ ?_
    refine ContDiffOnCompacts.congr (f := fun p z ↦ iteratedFDeriv ℝ 2 (u p) z ![w, v])
      (contDiffOnCompacts_zero_of_continuousOn
        ((continuous_eval_const (![w, v] : Fin 2 → ℂ)).comp_continuousOn hc)) fun p hp z hz ↦ ?_
    have hD : DifferentiableAt ℝ (fderiv ℝ (u p)) z :=
      (((h.contDiffOn_of_isStructure hJ hΩ hp).fderiv_of_isOpen (m := 1) hΩ (by norm_num)
        ).contDiffAt (hΩ.mem_nhds hz)).differentiableAt one_ne_zero
    rw [iteratedFDeriv_two_apply, fderiv_clm_apply hD (differentiableAt_const v)]
    simp
  | succ n ih =>
    intro P _ _ _ V _ _ _ J W u S Ω h hJ hS hΩ v
    exact_mod_cast h.contDiffOnCompacts_succ_fderiv_fderiv (hJ.of_le (by lia)) hS hΩ v
      (ih (h.paramTangent (hJ.of_le (by lia)) hS hΩ) hJ.tangentStructure (hS.prod isOpen_univ)
        hΩ v)

/-- Joint regularity for a structure which does not depend on the parameter. -/
private theorem contDiffOn_uncurry_of_isCurveFamily (n : ℕ) :
    ∀ {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      {J : V → V →L[ℝ] V} {W : Set V} {u : P → ℂ → V} {S : Set P} {Ω : Set ℂ},
      IsCurveFamily J W n u S Ω → IsStructure J W (n + 1) → IsOpen S → IsOpen Ω →
      ContDiffOn ℝ n (uncurry u) (S ×ˢ Ω) := by
  induction n with
  | zero =>
    intro P _ _ _ V _ _ _ J W u S Ω h _ _ hΩ
    exact contDiffOn_zero.2 (h.family.continuousOn_uncurry hΩ)
  | succ n ih =>
    intro P _ _ _ V _ _ _ J W u S Ω h hJ hS hΩ
    obtain ⟨-, hd, -⟩ := (contDiffOnCompacts_succ_iff (n := n) hS hΩ).1 (by exact_mod_cast h.family)
    have hn := h.of_le n.le_succ
    -- Both partial derivatives are components of `C^n` families for the induced structure.
    have hP : ContDiffOn ℝ n (fun x : P × ℂ ↦ fderiv ℝ (u · x.2) x.1) (S ×ˢ Ω) :=
      contDiffOn_clm_apply.2 fun q ↦ contDiff_snd.comp_contDiffOn
        ((ih (h.paramTangent (hJ.of_le (by lia)) hS hΩ) hJ.tangentStructure
          (hS.prod isOpen_univ) hΩ).comp (f := fun x : P × ℂ ↦ ((x.1, q), x.2))
            (by fun_prop) fun x (hx : x ∈ S ×ˢ Ω) ↦ ⟨⟨hx.1, trivial⟩, hx.2⟩)
    have hC : ContDiffOn ℝ n (fun x : P × ℂ ↦ fderiv ℝ (u x.1) x.2) (S ×ˢ Ω) :=
      contDiffOn_clm_apply.2 fun v ↦ contDiff_snd.comp_contDiffOn
        (ih (hn.pointTangent (hJ.of_le (by lia)) hΩ v
          (contDiffOnCompacts_fderiv_fderiv n hn hJ hS hΩ v)) hJ.tangentStructure hS hΩ)
    exact_mod_cast hS.contDiffOn_uncurry_succ_of_hasFDerivAt hΩ (n := n)
      (D₁ := fun p z ↦ fderiv ℝ (u · z) p) (D₂ := fun p z ↦ fderiv ℝ (u p) z)
      (fun p hp z hz ↦ (hd p hp z hz).hasFDerivAt) (fun p hp z hz ↦ h.hasFDerivAt hΩ hp hz) hP hC

/-- The case `n : ℕ` of `TauCeti.contDiffOn_uncurry_of_fderiv_apply_I_eq`. -/
private theorem contDiffOn_uncurry_of_fderiv_apply_I_eq_of_nat {P : Type u} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {n : ℕ} {J : P → V → V →L[ℝ] V} {W : Set (P × V)} {u : P → ℂ → V}
    {S : Set P} {Ω : Set ℂ} (hW : IsOpen W) (hJ : ContDiffOn ℝ (n + 1) (uncurry J) W)
    (hJJ : ∀ x ∈ W, ∀ v, J x.1 x.2 (J x.1 x.2 v) = -v) (hS : IsOpen S) (hΩ : IsOpen Ω)
    (huW : ∀ p ∈ S, ∀ z ∈ Ω, (p, u p z) ∈ W) (hu : ∀ p ∈ S, DifferentiableOn ℝ (u p) Ω)
    (hCR : ∀ p ∈ S, ∀ z ∈ Ω, fderiv ℝ (u p) z I = J p (u p z) (fderiv ℝ (u p) z 1))
    (hfam : ContDiffOnCompacts ℝ n u S Ω)
    (hfam' : ContDiffOnCompacts ℝ n (fun p z ↦ fderiv ℝ (u p) z) S Ω) :
    ContDiffOn ℝ n (uncurry u) (S ×ˢ Ω) := by
  -- The curves `z ↦ ((p, 0), u p z)` are holomorphic for one structure on `(P × P) × V`.
  let J₀ : P × P →L[ℝ] P × P := (-ContinuousLinearMap.snd ℝ P P).prod (.fst ℝ P P)
  let J' (x : (P × P) × V) : (P × P) × V →L[ℝ] (P × P) × V :=
    (J₀ ∘L .fst ℝ _ _).prod (J x.1.1 x.2 ∘L .snd ℝ _ _)
  let W' : Set ((P × P) × V) := (fun x ↦ (x.1.1, x.2)) ⁻¹' W
  have hstr : IsStructure J' W' (n + 1) := by
    refine ⟨hW.preimage (by fun_prop), ?_, fun x hx w ↦ ?_⟩
    · have h1 : ContDiffOn ℝ (n + 1) (fun x : (P × P) × V ↦ J x.1.1 x.2) W' :=
        hJ.comp (f := fun x : (P × P) × V ↦ (x.1.1, x.2)) (by fun_prop) fun x hx ↦ hx
      exact_mod_cast (ContinuousLinearMap.prodₗᵢ ℝ :
        (((P × P) × V →L[ℝ] P × P) × ((P × P) × V →L[ℝ] V)) ≃ₗᵢ[ℝ]
          ((P × P) × V →L[ℝ] (P × P) × V)).contDiff.comp_contDiffOn
            (contDiffOn_const.prodMk (h1.clm_comp contDiffOn_const))
    · have := hJJ _ hx w.2
      ext <;> simp [J', J₀, this]
  have hfd {p : P} (hp : p ∈ S) {z : ℂ} (hz : z ∈ Ω) :=
    (hasFDerivAt_const ((p, 0) : P × P) z).prodMk
      ((hu p hp).differentiableAt (hΩ.mem_nhds hz)).hasFDerivAt
  have hcurve : IsCurveFamily J' W' n (fun p z ↦ (((p, 0) : P × P), u p z)) S Ω :=
    isCurveFamily_of_hasFDerivAt hΩ (fun p hp z hz ↦ huW p hp z hz) (fun p hp z hz ↦ hfd hp hz)
      (fun p hp z hz ↦ by simp [J', hCR p hp z hz])
      ((ContDiffOnCompacts.const_right_of_contDiffOn (by fun_prop)).prodMk hfam)
      (((ContDiffOnCompacts.const_right_of_contDiffOn contDiffOn_const).prodMk
        hfam').continuousLinearMap_comp
        (ContinuousLinearMap.prodₗᵢ ℝ : ((ℂ →L[ℝ] P × P) × (ℂ →L[ℝ] V)) ≃ₗᵢ[ℝ]
          (ℂ →L[ℝ] (P × P) × V)).toContinuousLinearEquiv.toContinuousLinearMap)
  exact contDiff_snd.comp_contDiffOn (contDiffOn_uncurry_of_isCurveFamily n hcurve hstr hS hΩ)

/-- **Joint regularity of families of pseudoholomorphic curves.** Let `J p x`, for `(p, x)` in an
open subset `W` of `P × V`, be a complex structure on the finite-dimensional space `V`, of class
`C^(n+1)` in the parameter `p` and the point `x` together. Let `u p`, for `p` in an open set `S`,
be differentiable solutions of the Cauchy–Riemann equation `∂ₜu = J p (u) ∂ₛu` on an open set
`Ω ⊆ ℂ`, such that `p ↦ u p` and `p ↦ D(u p)` are `C^n` maps into the continuous functions on every
compact subset of `Ω`. Then `(p, z) ↦ u p z` is of class `C^n` on `S × Ω`. Here `n` is finite or
`∞`. -/
theorem contDiffOn_uncurry_of_fderiv_apply_I_eq {P : Type u} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {n : ℕ∞} {J : P → V → V →L[ℝ] V} {W : Set (P × V)} {u : P → ℂ → V}
    {S : Set P} {Ω : Set ℂ} (hW : IsOpen W) (hJ : ContDiffOn ℝ (n + 1) (uncurry J) W)
    (hJJ : ∀ x ∈ W, ∀ v, J x.1 x.2 (J x.1 x.2 v) = -v) (hS : IsOpen S) (hΩ : IsOpen Ω)
    (huW : ∀ p ∈ S, ∀ z ∈ Ω, (p, u p z) ∈ W) (hu : ∀ p ∈ S, DifferentiableOn ℝ (u p) Ω)
    (hCR : ∀ p ∈ S, ∀ z ∈ Ω, fderiv ℝ (u p) z I = J p (u p z) (fderiv ℝ (u p) z 1))
    (hfam : ContDiffOnCompacts ℝ n u S Ω)
    (hfam' : ContDiffOnCompacts ℝ n (fun p z ↦ fderiv ℝ (u p) z) S Ω) :
    ContDiffOn ℝ n (uncurry u) (S ×ˢ Ω) := by
  induction n using ENat.recTopCoe with
  | top =>
    -- A smooth family is `C^k` for every `k`, so the finite case applies to each order.
    refine contDiffOn_infty.2 fun k ↦ ?_
    have hk : (k : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by exact_mod_cast le_top
    exact contDiffOn_uncurry_of_fderiv_apply_I_eq_of_nat hW (hJ.of_le (by gcongr)) hJJ hS hΩ huW
      hu hCR (hfam.of_le hk) (hfam'.of_le hk)
  | coe n =>
    exact contDiffOn_uncurry_of_fderiv_apply_I_eq_of_nat hW (by exact_mod_cast hJ) hJJ hS hΩ huW hu
      hCR (by exact_mod_cast hfam) (by exact_mod_cast hfam')

end TauCeti
