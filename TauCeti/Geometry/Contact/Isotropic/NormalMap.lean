/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.ConformalSymplecticNormal.Bundle
public import TauCeti.Geometry.Contact.Isotropic.Distribution
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Riemannian
public import TauCeti.Topology.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.PartitionOfUnity.TangentCoordinates
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# The isotropic neighbourhood theorem with a prescribed conformal symplectic normal map

Let `D` and `D'` be contact structures on manifolds `M` and `N` of the same dimension, and let
`i : Q → M` and `j : Q → N` be closed embeddings, isotropic for `D` and `D'`. Their normal data are
the contact lines `TM ⧸ D` and `TN ⧸ D'` along `Q` and the conformal symplectic normal bundles
`CSN(i)` and `CSN(j)`, with fibres `(T_q Q)^⊥ ⧸ T_q Q`, where `(T_q Q)^⊥` is the Levi orthogonal of
the tangent image (`TauCeti.ConformalSymplecticNormal`,
`TauCeti.conformalSymplecticNormalPrebundle`). This file proves the isotropic neighbourhood
theorem with these normal data prescribed. Let `c q` be injective maps of contact lines, induced by
a smooth bundle map along `i` and `j`, and let `Ψ : CSN(i) → CSN(j)` be a smooth bundle map which
is conformally symplectic for the line-valued forms through `c`. Then there is a contactomorphism
`φ` between neighbourhoods of `i(Q)` and `j(Q)` with `φ ∘ i = j` which induces `c` on contact
lines and exactly `Ψ` on conformal symplectic normal spaces. The contact lines may be nontrivial
and `Q` need not be compact.

The isotropic neighbourhood theorem for first-order data, in
`TauCeti.Geometry.Contact.Isotropic.Distribution`, realizes the normal map of a smooth field `C` of
linear maps `T_(i q) M → T_(j q) N` which induces `c` on contact lines and is conformal on the Levi
orthogonals. The work here is to lift `Ψ` to such a field.

* **Normal representatives.** For a smooth metric `gN` on `N`, the `gN`-normal part
  `u - dj_q (P u)` of a representative `u` of a class of `CSN(j)` does not depend on the
  representative (`TauCeti.SmoothEmbedding.conformalSymplecticNormalLift`), lies in the contact
  hyperplane (`TauCeti.SmoothEmbedding.conformalSymplecticNormalLift_mem`), and depends smoothly
  on the class (`TauCeti.SmoothEmbedding.contMDiffAt_conformalSymplecticNormalLift`). A vector
  differing from it by a tangent vector of `j` is again a representative of the class
  (`TauCeti.SmoothEmbedding.exists_mk_eq_of_sub_conformalSymplecticNormalLift_mem_range`).
* **Admissible fields.** The linear maps `A` which induce `c` on contact lines and send every
  vector `u` of the Levi orthogonal of `i` to the normal representative of `Ψ [u]` up to a tangent
  vector of `j` form a convex set at each point. Every such map carries the Levi orthogonal of `i`
  into that of `j`, the tangent image of `i` into that of `j`, and `[u]` to `Ψ [u]`; when `Ψ` is
  conformally symplectic it carries the Levi form of `D` on the Levi orthogonal to that of `D'`.
* **Local lifts.** Near each point, the quotient of `i^* TM` by the Levi orthogonals has a smooth
  linear lift, which gives a smooth retraction `R` of `T_(i q) M` onto the Levi orthogonal. The
  field `C₀ - C₀ ∘ R + ℓ ∘ Ψ ∘ [·] ∘ R`, with `ℓ` the normal representatives, is admissible and
  smooth there. A partition of unity glues these local fields into a global smooth admissible
  field, to which the theorem for first-order data applies.

## Main results

All declarations are in the namespace `TauCeti.SmoothEmbedding`.

* `exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_mk_eq_of_isHorizontalMap`: the isotropic
  neighbourhood theorem, inducing a prescribed map of contact lines and a prescribed conformal
  symplectic normal map.
* `conformalSymplecticNormalLift`, `contMDiffAt_conformalSymplecticNormalLift`: the normal
  representatives of conformal symplectic normal classes, and their smoothness.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 2.5 (the conformal symplectic normal bundle and the isotropic neighbourhood
  theorem, there with an induced normal map only homotopic to the prescribed one).
* A. Weinstein, *Neighborhood classification of isotropic embeddings*, Journal of Differential
  Geometry 16 (1981), 125–128.
-/

public section

noncomputable section

open Bundle Set Function Module
open scoped Manifold ContDiff Topology

namespace TauCeti

namespace SmoothEmbedding

variable {E E' F H H' G M N Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {K : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold K ∞ N]
  [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q]
  {D : Π x : M, Submodule ℝ (TangentSpace I x)} {D' : Π y : N, Submodule ℝ (TangentSpace K y)}

/-! ### Normal representatives of conformal symplectic normal classes -/

section Lift

variable (j : SmoothEmbedding J K ∞ Q N)
  (gN : ContMDiffRiemannianMetric K ∞ F (fun y : N ↦ TangentSpace K y))

variable (D') in
/-- The **normal representative** of a conformal symplectic normal class of `j` at `q`: the
`gN`-normal part `u - dj_q (P u)` of any representative `u` in the Levi orthogonal of the tangent
image (`TauCeti.SmoothEmbedding.normalPart`). It does not depend on the representative, since the
normal part vanishes on the tangent image. -/
def conformalSymplecticNormalLift (q : Q) :
    ConformalSymplecticNormal J D' j q →ₗ[ℝ] TangentSpace K (j q) :=
  Submodule.liftQ _ ((j.normalPart gN q).toLinearMap ∘ₗ (D' (j q)).subtype ∘ₗ Submodule.subtype _)
    fun u hu ↦ by
      obtain ⟨t, ht⟩ := hu
      have h : ((u : D' (j q)) : TangentSpace K (j q)) = mfderiv J K j q t := ht.symm
      simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
        Submodule.coe_subtype, ContinuousLinearMap.coe_coe, h]
      exact j.normalPart_mfderiv gN q t

/-- The normal representative of the class of `u` is the normal part of `u`. -/
@[simp]
theorem conformalSymplecticNormalLift_mk (q : Q)
    (u : ((LinearMap.range (mfderiv J K j q).toLinearMap).comap (D' (j q)).subtype).orthogonalBilin
      (distributionLeviForm D' (j q))) :
    conformalSymplecticNormalLift D' j gN q (Submodule.Quotient.mk u) =
      j.normalPart gN q ((u : D' (j q)) : TangentSpace K (j q)) :=
  (rfl)

/-- `C^(∞ + 1)` charts on `N`, needed to apply the isotropy of horizontal maps at smoothness `∞`. -/
local instance instIsManifoldNormalBundleTarget : IsManifold K ((∞ : WithTop ℕ∞) + 1) N :=
  IsManifold.of_le (n := ∞) (by simp)

/-- A tangent vector which differs from the normal representative of a class `x` by a vector of
the tangent image of `j` is the image of a representative of `x`. -/
theorem exists_mk_eq_of_sub_conformalSymplecticNormalLift_mem_range
    (hD' : IsContactDistribution K ∞ D') (hj : IsHorizontalMap J D' j) {q : Q}
    (x : ConformalSymplecticNormal J D' j q) {w : TangentSpace K (j q)}
    (hw : w - conformalSymplecticNormalLift D' j gN q x ∈
      LinearMap.range (mfderiv J K j q).toLinearMap) :
    ∃ a : ((LinearMap.range (mfderiv J K j q).toLinearMap).comap (D' (j q)).subtype).orthogonalBilin
        (distributionLeviForm D' (j q)),
      ((a : D' (j q)) : TangentSpace K (j q)) = w ∧ Submodule.Quotient.mk a = x := by
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨t, ht⟩ := hw
  -- The tangent vector `dj (t - P r)` is isotropic, hence in the Levi orthogonal.
  set s := t - j.tangentialPart gN q ((r : D' (j q)) : TangentSpace K (j q))
  have hsD : mfderiv J K j q s ∈ D' (j q) := hj.mfderiv_mem q s
  have hsW : (⟨mfderiv J K j q s, hsD⟩ : D' (j q)) ∈
      (LinearMap.range (mfderiv J K j q).toLinearMap).comap (D' (j q)).subtype := ⟨s, rfl⟩
  have hsO := hj.le_orthogonalBilin hD' (by simp) (j.contMDiff.contMDiffAt.of_le (by simp)) hsW
  refine ⟨r + ⟨⟨mfderiv J K j q s, hsD⟩, hsO⟩, ?_, ?_⟩
  · simp only [conformalSymplecticNormalLift_mk, normalPart_apply] at ht
    simp only [s, Submodule.coe_add, map_sub]
    rw [ContinuousLinearMap.coe_coe] at ht
    rw [ht]
    abel
  · rw [Submodule.Quotient.mk_add]
    convert add_zero (Submodule.Quotient.mk (p := _) r)
    exact (Submodule.Quotient.mk_eq_zero _).2 hsW

/-- The normal representatives of conformal symplectic normal classes lie in the contact
hyperplanes. -/
theorem conformalSymplecticNormalLift_mem (hD' : IsContactDistribution K ∞ D')
    (hj : IsHorizontalMap J D' j) {q : Q} (x : ConformalSymplecticNormal J D' j q) :
    conformalSymplecticNormalLift D' j gN q x ∈ D' (j q) := by
  obtain ⟨a, ha, -⟩ := exists_mk_eq_of_sub_conformalSymplecticNormalLift_mem_range j gN hD' hj x
    (w := conformalSymplecticNormalLift D' j gN q x) (by rw [sub_self]; exact zero_mem _)
  rw [← ha]
  exact (a : D' (j q)).property

end Lift

/-! ### First-order data inducing a conformal symplectic normal map -/

section Data

variable (i : SmoothEmbedding J I ∞ Q M) (j : SmoothEmbedding J K ∞ Q N)
  (gN : ContMDiffRiemannianMetric K ∞ F (fun y : N ↦ TangentSpace K y))
  (c : ∀ q, (TangentSpace I (i q) ⧸ D (i q)) →ₗ[ℝ] TangentSpace K (j q) ⧸ D' (j q))
  (Ψ : ∀ q, ConformalSymplecticNormal J D i q →ₗ[ℝ] ConformalSymplecticNormal J D' j q)

variable (D D') in
/-- The linear maps `A : T_(i q) M → T_(j q) N` which induce `c q` on contact lines and send each
vector `u` of the Levi orthogonal of `i` to a vector differing from the normal representative of
`Ψ q [u]` by a tangent vector of `j`. They form a convex set, and every such map carries `[u]` to
`Ψ q [u]`. -/
private def normalDataSet (q : Q) : Set (TangentSpace I (i q) →L[ℝ] TangentSpace K (j q)) :=
  {A | (∀ v, (D' (j q)).mkQ (A v) = c q ((D (i q)).mkQ v)) ∧
    ∀ u : ((LinearMap.range (mfderiv J I i q).toLinearMap).comap (D (i q)).subtype).orthogonalBilin
        (distributionLeviForm D (i q)),
      A ((u : D (i q)) : TangentSpace I (i q)) -
          conformalSymplecticNormalLift D' j gN q (Ψ q (Submodule.Quotient.mk u)) ∈
        LinearMap.range (mfderiv J K j q).toLinearMap}

private theorem convex_normalDataSet (q : Q) :
    Convex ℝ (normalDataSet D D' i j gN c Ψ q) := by
  rintro A ⟨hAc, hAΨ⟩ B ⟨hBc, hBΨ⟩ a b - - hab
  refine ⟨fun v ↦ ?_, fun u ↦ ?_⟩
  · simp only [add_apply, smul_apply, map_add, map_smul,
      hAc, hBc, ← add_smul, hab, one_smul]
  · have h : (a • A + b • B) ((u : D (i q)) : TangentSpace I (i q)) -
        conformalSymplecticNormalLift D' j gN q (Ψ q (Submodule.Quotient.mk u)) =
        a • (A ((u : D (i q)) : TangentSpace I (i q)) -
          conformalSymplecticNormalLift D' j gN q (Ψ q (Submodule.Quotient.mk u))) +
        b • (B ((u : D (i q)) : TangentSpace I (i q)) -
          conformalSymplecticNormalLift D' j gN q (Ψ q (Submodule.Quotient.mk u))) := by
      rw [smul_sub, smul_sub, add_apply, smul_apply, smul_apply]
      nth_rewrite 1 [← one_smul ℝ (conformalSymplecticNormalLift D' j gN q
        (Ψ q (Submodule.Quotient.mk u)))]
      rw [← hab, add_smul]
      abel
    rw [h]
    exact add_mem (Submodule.smul_mem _ _ (hAΨ u)) (Submodule.smul_mem _ _ (hBΨ u))

/-- `C^(∞ + 1)` charts on `M`, needed to apply the isotropy of horizontal maps at smoothness `∞`. -/
local instance instIsManifoldNormalBundleSource : IsManifold I ((∞ : WithTop ℕ∞) + 1) M :=
  IsManifold.of_le (n := ∞) (by simp)

variable {i j gN c Ψ} {q : Q} {A : TangentSpace I (i q) →L[ℝ] TangentSpace K (j q)}

/-- A map of `normalDataSet` sends a vector of the Levi orthogonal of `i` to a vector of the Levi
orthogonal of `j` whose class is the image under `Ψ` of the class of the original vector. -/
private theorem exists_mk_eq_of_mem_normalDataSet (hD' : IsContactDistribution K ∞ D')
    (hj : IsHorizontalMap J D' j) (hA : A ∈ normalDataSet D D' i j gN c Ψ q)
    (u : ((LinearMap.range (mfderiv J I i q).toLinearMap).comap (D (i q)).subtype).orthogonalBilin
      (distributionLeviForm D (i q))) {t : TangentSpace J q} :
    ∃ a : ((LinearMap.range (mfderiv J K j q).toLinearMap).comap (D' (j q)).subtype).orthogonalBilin
        (distributionLeviForm D' (j q)),
      ((a : D' (j q)) : TangentSpace K (j q)) =
          A ((u : D (i q)) : TangentSpace I (i q)) + mfderiv J K j q t ∧
        Submodule.Quotient.mk a = Ψ q (Submodule.Quotient.mk u) := by
  refine exists_mk_eq_of_sub_conformalSymplecticNormalLift_mem_range j gN hD' hj _ ?_
  rw [add_sub_right_comm]
  exact add_mem (hA.2 u) ⟨t, rfl⟩

/-- A map of `normalDataSet` carries the tangent image of `i` into that of `j`. -/
private theorem exists_apply_mfderiv_eq_of_mem_normalDataSet (hD : IsContactDistribution I ∞ D)
    (hi : IsHorizontalMap J D i) (hA : A ∈ normalDataSet D D' i j gN c Ψ q)
    (t : TangentSpace J q) : ∃ t', A (mfderiv J I i q t) = mfderiv J K j q t' := by
  have htD : mfderiv J I i q t ∈ D (i q) := hi.mfderiv_mem q t
  have htW : (⟨mfderiv J I i q t, htD⟩ : D (i q)) ∈
      (LinearMap.range (mfderiv J I i q).toLinearMap).comap (D (i q)).subtype := ⟨t, rfl⟩
  have htO := hi.le_orthogonalBilin hD (by simp) (i.contMDiff.contMDiffAt.of_le (by simp)) htW
  obtain ⟨t', ht'⟩ := hA.2 ⟨⟨mfderiv J I i q t, htD⟩, htO⟩
  have h0 : (Submodule.Quotient.mk ⟨⟨mfderiv J I i q t, htD⟩, htO⟩ :
      ConformalSymplecticNormal J D i q) = 0 := (Submodule.Quotient.mk_eq_zero _).2 htW
  rw [h0, map_zero, map_zero, sub_zero] at ht'
  exact ⟨t', ht'.symm⟩

/-- A map of `normalDataSet` carries the Levi orthogonal of `i` into that of `j`. -/
private theorem mem_leviOrthogonal_of_mem_normalDataSet (hD' : IsContactDistribution K ∞ D')
    (hj : IsHorizontalMap J D' j) (hA : A ∈ normalDataSet D D' i j gN c Ψ q)
    {v : TangentSpace I (i q)} (hv : v ∈ leviOrthogonal J D i q) :
    A v ∈ leviOrthogonal J D' j q := by
  rw [← map_subtype_orthogonalBilin_eq_leviOrthogonal] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  obtain ⟨a, ha, -⟩ := exists_mk_eq_of_mem_normalDataSet hD' hj hA ⟨u, hu⟩ (t := 0)
  rw [map_zero, add_zero] at ha
  rw [← map_subtype_orthogonalBilin_eq_leviOrthogonal]
  exact ⟨a, a.property, ha⟩

/-- A map of `normalDataSet` carries the Levi form of `D` on the Levi orthogonal of `i` to that of
`D'`, through `c`, when `Ψ` is conformally symplectic for `c`. -/
private theorem distributionLeviForm_of_mem_normalDataSet (hD' : IsContactDistribution K ∞ D')
    (hj : IsHorizontalMap J D' j)
    (hΨ : ∀ a b, conformalSymplecticNormalForm J D' j q (Ψ q a) (Ψ q b) =
      c q (conformalSymplecticNormalForm J D i q a b))
    (hA : A ∈ normalDataSet D D' i j gN c Ψ q) (v w : D (i q)) (hv : A v ∈ D' (j q))
    (hw : A w ∈ D' (j q)) (hvL : (v : TangentSpace I (i q)) ∈ leviOrthogonal J D i q)
    (hwL : (w : TangentSpace I (i q)) ∈ leviOrthogonal J D i q) :
    distributionLeviForm D' (j q) ⟨A v, hv⟩ ⟨A w, hw⟩ =
      c q (distributionLeviForm D (i q) v w) := by
  rw [← map_subtype_orthogonalBilin_eq_leviOrthogonal] at hvL hwL
  obtain ⟨u, hu, huv⟩ := hvL
  obtain ⟨u', hu', huw⟩ := hwL
  obtain rfl : u = v := Subtype.ext huv
  obtain rfl : u' = w := Subtype.ext huw
  obtain ⟨a, ha, hau⟩ := exists_mk_eq_of_mem_normalDataSet hD' hj hA ⟨u, hu⟩ (t := 0)
  obtain ⟨b, hb, hbu⟩ := exists_mk_eq_of_mem_normalDataSet hD' hj hA ⟨u', hu'⟩ (t := 0)
  rw [map_zero, add_zero] at ha hb
  have hav : (⟨A u, hv⟩ : D' (j q)) = a := Subtype.ext ha.symm
  have hbw : (⟨A u', hw⟩ : D' (j q)) = b := Subtype.ext hb.symm
  rw [hav, hbw, ← conformalSymplecticNormalForm_mk, hau, hbu, hΨ, conformalSymplecticNormalForm_mk]

end Data

/-! ### The neighbourhood theorem -/

section Theorem

variable [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N]
  [Nonempty Q]

omit [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N] [Nonempty Q] in
/-- Near every point of `Q`, a smooth field of retractions of `T_(i q) M` onto the Levi orthogonal
of the tangent image of `i`. -/
private theorem exists_contMDiffAt_leviRetraction (hD : IsContactDistribution I ∞ D)
    (i : SmoothEmbedding J I ∞ Q M) (hi : IsHorizontalMap J D i) (q₀ : Q) :
    ∃ U : Set Q, IsOpen U ∧ q₀ ∈ U ∧
      ∃ R : ∀ q, TangentSpace I (i q) →ₗ[ℝ] TangentSpace I (i q),
        (∀ q ∈ U, ∀ v, R q v ∈ leviOrthogonal J D i q) ∧
        (∀ q ∈ U, ∀ v ∈ leviOrthogonal J D i q, R q v = v) ∧
        ∀ p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)), p.proj ∈ U →
          ContMDiffAt (J.prod 𝓘(ℝ, E)) (J.prod 𝓘(ℝ, E)) ∞
            (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦
              TotalSpace.mk' E (E := (i : Q → M) *ᵖ (TangentSpace I)) p.proj
                (R p.proj p.snd)) p := by
  have hinj (q : Q) : Injective (mfderiv J I i q) := i.isImmersion.mfderiv_injective (by simp) q
  have := Bundle.Pullback.contMDiffVectorBundle (n := ∞) (F := E) (E := TangentSpace I)
    (IB := I) (IB' := J) i.contMDiff
  -- The Levi orthogonals, typed as subspaces of the fibres of `i^* TM`, so that their quotients
  -- carry the module structures of these fibres.
  let V (q : Q) : Submodule ℝ (((i : Q → M) *ᵖ (TangentSpace I)) q) := leviOrthogonal J D i q
  have hV : HasLocalContMDiffSubbundleFrames (E := (i : Q → M) *ᵖ (TangentSpace I)) J ∞ E
      (Fin (finrank ℝ E - (finrank ℝ E' + 1))) V :=
    hasLocalContMDiffSubbundleFrames_leviOrthogonal hD i.contMDiff hi hinj
  have hκ : Fintype.card (Fin (finrank ℝ E - (finrank ℝ E' + 1))) +
      Fintype.card (Fin (finrank ℝ E' + 1)) = finrank ℝ E := by
    have := hi.two_mul_finrank_add_one_le hD (n := ∞) (by simp)
      (i.contMDiff.contMDiffAt.of_le (by simp)) (hinj q₀)
    simp only [Fintype.card_fin]
    omega
  let := (hV.quotientPrebundle hκ).totalSpaceTopology
  let := (hV.quotientPrebundle hκ).toFiberBundle
  obtain ⟨U, hU, hq₀, L, hL, hLn⟩ := hV.exists_contMDiffAt_linearMap_mk_eq hκ q₀
  -- The retractions `v ↦ v - L [v]`, read in the fibres of `i^* TM`.
  let R (q : Q) : ((i : Q → M) *ᵖ (TangentSpace I)) q →ₗ[ℝ] ((i : Q → M) *ᵖ (TangentSpace I)) q :=
    LinearMap.id - L q ∘ₗ (V q).mkQ
  have hRV (q : Q) (hq : q ∈ U) (v : ((i : Q → M) *ᵖ (TangentSpace I)) q) : R q v ∈ V q := by
    rw [← Submodule.Quotient.mk_eq_zero, LinearMap.sub_apply, Submodule.Quotient.mk_sub,
      LinearMap.comp_apply, Submodule.mkQ_apply, hL q hq, LinearMap.id_apply, sub_self]
  have hRid (q : Q) (v : ((i : Q → M) *ᵖ (TangentSpace I)) q) (hv : v ∈ V q) : R q v = v := by
    rw [LinearMap.sub_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero (V q)).2 hv, map_zero, sub_zero, LinearMap.id_apply]
  refine ⟨U, hU, hq₀, R, hRV, fun q _ ↦ hRid q, fun p hp ↦ ?_⟩
  · have h₀ : ContMDiffAt (J.prod 𝓘(ℝ, E)) (J.prod 𝓘(ℝ, E)) ∞
        (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦
          TotalSpace.mk' E (E := (i : Q → M) *ᵖ (TangentSpace I)) p.proj p.snd) p :=
      contMDiffAt_id
    have h₁ := (hLn _ hp).comp p (hV.contMDiff_totalSpace_mkQ hκ).contMDiffAt
    exact ContMDiffAt.sub_sectionAlong h₀ h₁

omit [T2Space M] [SecondCountableTopology M] [SecondCountableTopology N] in
/-- The normal representatives of the classes of the conformal symplectic normal bundle of `j`
depend smoothly on the class: along a map `g` into that bundle which is smooth at `x₀`, the
normal representatives of the values of `g` form a map into `TN` smooth at `x₀`. -/
theorem contMDiffAt_conformalSymplecticNormalLift {EX HX X : Type*} [NormedAddCommGroup EX]
    [NormedSpace ℝ EX] [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X]
    [ChartedSpace HX X] (hD' : IsContactDistribution K ∞ D') {j : SmoothEmbedding J K ∞ Q N}
    (hj : IsHorizontalMap J D' j)
    (gN : ContMDiffRiemannianMetric K ∞ F (fun y : N ↦ TangentSpace K y))
    {g : X → TotalSpace (Fin (finrank ℝ F - 2 * finrank ℝ E' - 1) → ℝ)
      (fun q ↦ ConformalSymplecticNormal J D' j q)} {x₀ : X}
    (hg : letI := (conformalSymplecticNormalPrebundle hD' j.contMDiff hj
        fun q ↦ j.isImmersion.mfderiv_injective (by simp) q).totalSpaceTopology
      letI := (conformalSymplecticNormalPrebundle hD' j.contMDiff hj
        fun q ↦ j.isImmersion.mfderiv_injective (by simp) q).toFiberBundle
      ContMDiffAt IX (J.prod 𝓘(ℝ, Fin (finrank ℝ F - 2 * finrank ℝ E' - 1) → ℝ)) ∞ g x₀) :
    ContMDiffAt IX (K.prod 𝓘(ℝ, F)) ∞
      (fun x ↦ (⟨j (g x).proj, conformalSymplecticNormalLift D' j gN (g x).proj (g x).snd⟩ :
        TangentBundle K N)) x₀ := by
  have hinj (q : Q) : Injective (mfderiv J K j q) := j.isImmersion.mfderiv_injective (by simp) q
  let := hD'.isContMDiffDistribution.fiberBundle
  let := hD'.isContMDiffDistribution.vectorBundle
  have := hD'.isContMDiffDistribution.contMDiffVectorBundle
  have := Bundle.Pullback.contMDiffVectorBundle (n := ∞) (F := Fin (finrank ℝ F - 1) → ℝ)
    (E := fun x ↦ D' x) (IB := K) (IB' := J) j.contMDiff
  let := subbundleTopology (Fin (finrank ℝ F - 1) → ℝ) (E := (j : Q → N) *ᵖ fun x ↦ D' x)
    (F' := Fin (finrank ℝ F - (finrank ℝ E' + 1)) → ℝ) (leviOrthogonalPullback J D' j)
  let := (hasLocalContMDiffSubbundleFrames_orthogonalBilin hD' j.contMDiff hj hinj).fiberBundle
  let := (hasLocalContMDiffSubbundleFrames_orthogonalBilin hD' j.contMDiff hj hinj).vectorBundle
  have := contMDiffVectorBundle_leviOrthogonalPullback hD' j.contMDiff hj hinj
  rw [conformalSymplecticNormalPrebundle_eq hD' j.contMDiff hj hinj] at hg
  have hT := hasLocalContMDiffSubbundleFrames_comap_range hD' j.contMDiff hj hinj
  have hκ := hj.card_add_card_eq_finrank hD' j.contMDiff hinj
  -- Near `x₀`, the values of `g` are the classes of a smooth map into the Levi orthogonals.
  obtain ⟨σ, hσ, hσg⟩ := (hT.contMDiffAt_totalSpace_iff_exists_mk_eq hκ).1 hg
  have hproj : ContMDiffAt IX J ∞ (fun x ↦ (g x).proj) x₀ :=
    (contMDiffAt_totalSpace_iff.1 hσ).1
  -- The representatives, read in `TN` along `j` and then in `j^* TN`.
  have h₁ : ContMDiffAt IX (K.prod 𝓘(ℝ, F)) ∞
      (fun x ↦ (⟨j (g x).proj, (σ x).val.val⟩ : TangentBundle K N)) x₀ :=
    hD'.isContMDiffDistribution.contMDiff_totalSpace_inclusion.contMDiffAt.comp x₀
      ((Bundle.Pullback.contMDiffAt_iff j j.contMDiff.contMDiffAt).1
        ((hasLocalContMDiffSubbundleFrames_orthogonalBilin hD' j.contMDiff hj hinj
          ).contMDiff_totalSpace_inclusion.contMDiffAt.comp x₀ hσ)).2
  have h₂ : ContMDiffAt IX (J.prod 𝓘(ℝ, F)) ∞
      (fun x ↦ TotalSpace.mk' F (E := (j : Q → N) *ᵖ (TangentSpace K)) (g x).proj
        (σ x).val.val) x₀ :=
    (Bundle.Pullback.contMDiffAt_iff j j.contMDiff.contMDiffAt).2 ⟨hproj, h₁⟩
  have h₃ := (Bundle.Pullback.contMDiffAt_iff j j.contMDiff.contMDiffAt).1
    ((j.contMDiff_normalPart gN).contMDiffAt.comp x₀ h₂)
  refine h₃.2.congr_of_eventuallyEq ?_
  filter_upwards [hσg] with x hx
  rw [← hx]
  rfl

variable (D) in
/-- The projection of `T_(i q) M` onto the Levi orthogonal of the tangent image of `i`, along a
complement chosen at `q`, read in the contact hyperplane. -/
private def leviProj (i : SmoothEmbedding J I ∞ Q M) (q : Q) :
    TangentSpace I (i q) →ₗ[ℝ]
      ((LinearMap.range (mfderiv J I i q).toLinearMap).comap (D (i q)).subtype).orthogonalBilin
        (distributionLeviForm D (i q)) :=
  LinearMap.codRestrict _ (LinearMap.codRestrict (D (i q))
    ((leviOrthogonal J D i q).subtype ∘ₗ (leviOrthogonal J D i q).projectionOnto _
      (Classical.choose_spec (leviOrthogonal J D i q).exists_isCompl))
    fun _ ↦ leviOrthogonal_le (Submodule.coe_mem _))
    fun v w hw ↦ (mem_leviOrthogonal_iff.1 (((leviOrthogonal J D i q).projectionOnto _
      (Classical.choose_spec (leviOrthogonal J D i q).exists_isCompl)) v).property).2 w hw

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ Q] [SecondCountableTopology M]
  [SecondCountableTopology N] [T2Space M] [T2Space N] [Nonempty Q] in
/-- On the Levi orthogonal, `leviProj` is the identity. -/
private theorem coe_leviProj_of_mem (i : SmoothEmbedding J I ∞ Q M) {q : Q}
    {v : TangentSpace I (i q)} (hv : v ∈ leviOrthogonal J D i q) :
    ((leviProj D i q v : D (i q)) : TangentSpace I (i q)) = v := by
  -- `leviProj` is the projection onto the Levi orthogonal followed by two restrictions of the
  -- codomain, which do not change the underlying vector.
  change (((leviOrthogonal J D i q).projectionOnto _
      (Classical.choose_spec (leviOrthogonal J D i q).exists_isCompl) v :
        leviOrthogonal J D i q) : TangentSpace I (i q)) = v
  rw [Submodule.projectionOnto_apply_of_mem_left _ hv]

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ Q] [SecondCountableTopology M]
  [SecondCountableTopology N] [T2Space M] [T2Space N] [Nonempty Q] in
/-- On the Levi orthogonal, `leviProj` sends the underlying vector of `u` back to `u`. -/
private theorem leviProj_coe (i : SmoothEmbedding J I ∞ Q M) {q : Q}
    (u : ((LinearMap.range (mfderiv J I i q).toLinearMap).comap (D (i q)).subtype).orthogonalBilin
      (distributionLeviForm D (i q))) :
    leviProj D i q ((u : D (i q)) : TangentSpace I (i q)) = u := by
  have hu : ((u : D (i q)) : TangentSpace I (i q)) ∈ leviOrthogonal J D i q := by
    rw [← map_subtype_orthogonalBilin_eq_leviOrthogonal]
    exact ⟨u, u.property, rfl⟩
  exact Subtype.ext (Subtype.ext (coe_leviProj_of_mem i hu))

omit [SecondCountableTopology M] [SecondCountableTopology N] [T2Space N] in
/-- Along a smooth field `R` of maps into the Levi orthogonal of `i` over an open set `U`, the
classes `[leviProj (R v)]` in the conformal symplectic normal bundle of `i` depend smoothly on `v`
at the points over `U`. -/
private theorem contMDiffAt_mk_leviProj (hD : IsContactDistribution I ∞ D)
    (i : SmoothEmbedding J I ∞ Q M) (hi : IsHorizontalMap J D i) {U : Set Q} (hU : IsOpen U)
    {R : ∀ q, TangentSpace I (i q) →ₗ[ℝ] TangentSpace I (i q)}
    (hRL : ∀ q ∈ U, ∀ v, R q v ∈ leviOrthogonal J D i q)
    {p₀ : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I))} (hp₀ : p₀.proj ∈ U)
    (hR : ContMDiffAt (J.prod 𝓘(ℝ, E)) (J.prod 𝓘(ℝ, E)) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦
        TotalSpace.mk' E (E := (i : Q → M) *ᵖ (TangentSpace I)) p.proj (R p.proj p.snd)) p₀) :
    letI := (conformalSymplecticNormalPrebundle hD i.contMDiff hi
      fun q ↦ i.isImmersion.mfderiv_injective (by simp) q).totalSpaceTopology
    letI := (conformalSymplecticNormalPrebundle hD i.contMDiff hi
      fun q ↦ i.isImmersion.mfderiv_injective (by simp) q).toFiberBundle
    ContMDiffAt (J.prod 𝓘(ℝ, E)) (J.prod 𝓘(ℝ, Fin (finrank ℝ E - 2 * finrank ℝ E' - 1) → ℝ)) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦
        TotalSpace.mk' (Fin (finrank ℝ E - 2 * finrank ℝ E' - 1) → ℝ)
          (E := fun q ↦ ConformalSymplecticNormal J D i q) p.proj
          (Submodule.Quotient.mk (leviProj D i p.proj (R p.proj p.snd)))) p₀ := by
  have hinj (q : Q) : Injective (mfderiv J I i q) := i.isImmersion.mfderiv_injective (by simp) q
  let := hD.isContMDiffDistribution.fiberBundle
  let := hD.isContMDiffDistribution.vectorBundle
  have := hD.isContMDiffDistribution.contMDiffVectorBundle
  have := Bundle.Pullback.contMDiffVectorBundle (n := ∞) (F := Fin (finrank ℝ E - 1) → ℝ)
    (E := fun x ↦ D x) (IB := I) (IB' := J) i.contMDiff
  let := subbundleTopology (Fin (finrank ℝ E - 1) → ℝ) (E := (i : Q → M) *ᵖ fun x ↦ D x)
    (F' := Fin (finrank ℝ E - (finrank ℝ E' + 1)) → ℝ) (leviOrthogonalPullback J D i)
  let := (hasLocalContMDiffSubbundleFrames_orthogonalBilin hD i.contMDiff hi hinj).fiberBundle
  let := (hasLocalContMDiffSubbundleFrames_orthogonalBilin hD i.contMDiff hi hinj).vectorBundle
  have := contMDiffVectorBundle_leviOrthogonalPullback hD i.contMDiff hi hinj
  rw [conformalSymplecticNormalPrebundle_eq hD i.contMDiff hi hinj]
  have hT := hasLocalContMDiffSubbundleFrames_comap_range hD i.contMDiff hi hinj
  have hκ := hi.card_add_card_eq_finrank hD i.contMDiff hinj
  have hproj : ContMDiffAt (J.prod 𝓘(ℝ, E)) J ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦ p.proj) p₀ :=
    (Bundle.contMDiff_proj _).contMDiffAt
  -- Near `p₀` the projections `leviProj (R v)` are the vectors `R v`, smooth in `TM`.
  have h₁ : ContMDiffAt (J.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦
        (⟨i p.proj, ((leviProj D i p.proj (R p.proj p.snd) : D (i p.proj)) :
          TangentSpace I (i p.proj))⟩ : TangentBundle I M)) p₀ := by
    refine ((Bundle.Pullback.contMDiffAt_iff i i.contMDiff.contMDiffAt).1
      hR).2.congr_of_eventuallyEq ?_
    filter_upwards [hproj.continuousAt.preimage_mem_nhds (hU.mem_nhds hp₀)] with p hp
    rw [coe_leviProj_of_mem i (hRL p.proj hp p.snd)]
    rfl
  have h₂ := hD.isContMDiffDistribution.contMDiffAt_totalSpace_mk h₁
    fun p ↦ (leviProj D i p.proj (R p.proj p.snd)).val.property
  have h₃ : ContMDiffAt (J.prod 𝓘(ℝ, E)) (J.prod 𝓘(ℝ, Fin (finrank ℝ E - 1) → ℝ)) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦ TotalSpace.mk'
        (Fin (finrank ℝ E - 1) → ℝ) (E := (i : Q → M) *ᵖ fun x ↦ D x) p.proj
        (leviProj D i p.proj (R p.proj p.snd)).val) p₀ :=
    (Bundle.Pullback.contMDiffAt_iff i i.contMDiff.contMDiffAt).2 ⟨hproj, h₂⟩
  have h₄ := (hasLocalContMDiffSubbundleFrames_orthogonalBilin hD i.contMDiff hi hinj
    ).contMDiffAt_totalSpace_mk le_rfl h₃
      fun p ↦ (leviProj D i p.proj (R p.proj p.snd)).property
  exact (hT.contMDiffAt_totalSpace_iff_exists_mk_eq hκ).2
    ⟨fun p ↦ leviProj D i p.proj (R p.proj p.snd), h₄, .of_forall fun _ ↦ rfl⟩

omit [SecondCountableTopology M] [SecondCountableTopology N] in
/-- **Local smooth lifts of conformal symplectic normal maps.** Near every point of `Q` there is a
field of linear maps along `i` and `j`, smooth in tangent coordinates, in `normalDataSet`: the
field `C₀ - C₀ ∘ R + ℓ ∘ Ψ ∘ [·] ∘ R` for a local smooth retraction `R` onto the Levi orthogonal
of `i` and the normal representatives `ℓ`. -/
private theorem exists_local_mem_normalDataSet (hD : IsContactDistribution I ∞ D)
    (hD' : IsContactDistribution K ∞ D') (i : SmoothEmbedding J I ∞ Q M)
    (j : SmoothEmbedding J K ∞ Q N) (hi : IsHorizontalMap J D i) (hj : IsHorizontalMap J D' j)
    (gN : ContMDiffRiemannianMetric K ∞ F (fun y : N ↦ TangentSpace K y))
    (c : ∀ q, (TangentSpace I (i q) ⧸ D (i q)) →ₗ[ℝ] TangentSpace K (j q) ⧸ D' (j q))
    {C₀ : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (j q)}
    (hC₀ : ContMDiff (J.prod 𝓘(ℝ, E)) (K.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦
        (⟨j p.proj, C₀ p.proj p.snd⟩ : TangentBundle K N)))
    (hC₀c : ∀ q v, (D' (j q)).mkQ (C₀ q v) = c q ((D (i q)).mkQ v))
    (Ψ : ∀ q, ConformalSymplecticNormal J D i q →ₗ[ℝ] ConformalSymplecticNormal J D' j q)
    (hΨ : letI := (conformalSymplecticNormalPrebundle hD i.contMDiff hi
        fun q ↦ i.isImmersion.mfderiv_injective (by simp) q).totalSpaceTopology
      letI := (conformalSymplecticNormalPrebundle hD i.contMDiff hi
        fun q ↦ i.isImmersion.mfderiv_injective (by simp) q).toFiberBundle
      letI := (conformalSymplecticNormalPrebundle hD' j.contMDiff hj
        fun q ↦ j.isImmersion.mfderiv_injective (by simp) q).totalSpaceTopology
      letI := (conformalSymplecticNormalPrebundle hD' j.contMDiff hj
        fun q ↦ j.isImmersion.mfderiv_injective (by simp) q).toFiberBundle
      ContMDiff (J.prod 𝓘(ℝ, Fin (finrank ℝ E - 2 * finrank ℝ E' - 1) → ℝ))
        (J.prod 𝓘(ℝ, Fin (finrank ℝ F - 2 * finrank ℝ E' - 1) → ℝ)) ∞
        (fun p : TotalSpace (Fin (finrank ℝ E - 2 * finrank ℝ E' - 1) → ℝ)
            (fun q ↦ ConformalSymplecticNormal J D i q) ↦
          TotalSpace.mk' (Fin (finrank ℝ F - 2 * finrank ℝ E' - 1) → ℝ)
            (E := fun q ↦ ConformalSymplecticNormal J D' j q) p.proj (Ψ p.proj p.snd)))
    (q₀ : Q) :
    ∃ U : Set Q, IsOpen U ∧ q₀ ∈ U ∧
      ∃ A : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (j q),
        (∀ q ∈ U, ContMDiffAt J 𝓘(ℝ, E →L[ℝ] F) ∞ (inTangentCoordinates I K i j A q) q) ∧
        ∀ q ∈ U, A q ∈ normalDataSet D D' i j gN c Ψ q := by
  obtain ⟨U, hU, hq₀, R, hRL, hRid, hR⟩ := exists_contMDiffAt_leviRetraction hD i hi q₀
  let := (conformalSymplecticNormalPrebundle hD i.contMDiff hi
    fun q ↦ i.isImmersion.mfderiv_injective (by simp) q).totalSpaceTopology
  let := (conformalSymplecticNormalPrebundle hD i.contMDiff hi
    fun q ↦ i.isImmersion.mfderiv_injective (by simp) q).toFiberBundle
  let := (conformalSymplecticNormalPrebundle hD' j.contMDiff hj
    fun q ↦ j.isImmersion.mfderiv_injective (by simp) q).totalSpaceTopology
  let := (conformalSymplecticNormalPrebundle hD' j.contMDiff hj
    fun q ↦ j.isImmersion.mfderiv_injective (by simp) q).toFiberBundle
  let A (q : Q) : TangentSpace I (i q) →L[ℝ] TangentSpace K (j q) :=
    C₀ q - (C₀ q).comp (LinearMap.toContinuousLinearMap (R q)) +
      LinearMap.toContinuousLinearMap (conformalSymplecticNormalLift D' j gN q ∘ₗ Ψ q ∘ₗ
        Submodule.mkQ _ ∘ₗ leviProj D i q ∘ₗ R q)
  have hA (p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I))) (hp : p.proj ∈ U) :
      ContMDiffAt (J.prod 𝓘(ℝ, E)) (K.prod 𝓘(ℝ, F)) ∞
        (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦
          (⟨j p.proj, A p.proj p.snd⟩ : TangentBundle K N)) p := by
    have t₂ := (hC₀ _).comp p (hR p hp)
    have t₃ := contMDiffAt_conformalSymplecticNormalLift hD' hj gN
      ((hΨ _).comp p (contMDiffAt_mk_leviProj hD i hi hU hRL hp (hR p hp)))
    exact ContMDiffAt.add_sectionAlong (ContMDiffAt.sub_sectionAlong (hC₀ p) t₂) t₃
  refine ⟨U, hU, hq₀, A, fun q hq ↦ Bundle.Pullback.contMDiffAt_inCoordinates_of_contMDiffAt i
    (⟨j, j.contMDiff.continuous⟩ : C(Q, N)) (j.contMDiff q) A fun v ↦ hA ⟨q, v⟩ hq,
    fun q hq ↦ ⟨fun v ↦ ?_, fun u ↦ ?_⟩⟩
  · have h₁ : (D (i q)).mkQ (R q v) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (leviOrthogonal_le (hRL q hq v))
    have h₂ := (Submodule.Quotient.mk_eq_zero _).2
      (conformalSymplecticNormalLift_mem j gN hD' hj
        (Ψ q (Submodule.Quotient.mk (leviProj D i q (R q v)))))
    simp only [A, add_apply, sub_apply,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      Submodule.mkQ_apply, map_add, map_sub, hC₀c, h₁, map_zero, sub_zero, h₂, add_zero]
  · have hu : ((u : D (i q)) : TangentSpace I (i q)) ∈ leviOrthogonal J D i q := by
      rw [← map_subtype_orthogonalBilin_eq_leviOrthogonal]
      exact ⟨u, u.property, rfl⟩
    simp only [A, add_apply, sub_apply,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      Submodule.mkQ_apply, hRid q hq _ hu, leviProj_coe, sub_self, zero_add]
    exact zero_mem _

omit [SecondCountableTopology N] in
/-- **Smooth lifts of conformal symplectic normal maps.** Under the hypotheses of the
neighbourhood theorem, there is a field `C` of linear maps along `i` and `j`, smooth on the
pulled-back tangent bundle, in `normalDataSet` at every point. -/
private theorem exists_contMDiff_mem_normalDataSet (hD : IsContactDistribution I ∞ D)
    (hD' : IsContactDistribution K ∞ D') (i : SmoothEmbedding J I ∞ Q M)
    (j : SmoothEmbedding J K ∞ Q N) (hi : IsHorizontalMap J D i) (hj : IsHorizontalMap J D' j)
    (gN : ContMDiffRiemannianMetric K ∞ F (fun y : N ↦ TangentSpace K y))
    (c : ∀ q, (TangentSpace I (i q) ⧸ D (i q)) →ₗ[ℝ] TangentSpace K (j q) ⧸ D' (j q))
    {C₀ : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (j q)}
    (hC₀ : ContMDiff (J.prod 𝓘(ℝ, E)) (K.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦
        (⟨j p.proj, C₀ p.proj p.snd⟩ : TangentBundle K N)))
    (hC₀c : ∀ q v, (D' (j q)).mkQ (C₀ q v) = c q ((D (i q)).mkQ v))
    (Ψ : ∀ q, ConformalSymplecticNormal J D i q →ₗ[ℝ] ConformalSymplecticNormal J D' j q)
    (hΨ : letI := (conformalSymplecticNormalPrebundle hD i.contMDiff hi
        fun q ↦ i.isImmersion.mfderiv_injective (by simp) q).totalSpaceTopology
      letI := (conformalSymplecticNormalPrebundle hD i.contMDiff hi
        fun q ↦ i.isImmersion.mfderiv_injective (by simp) q).toFiberBundle
      letI := (conformalSymplecticNormalPrebundle hD' j.contMDiff hj
        fun q ↦ j.isImmersion.mfderiv_injective (by simp) q).totalSpaceTopology
      letI := (conformalSymplecticNormalPrebundle hD' j.contMDiff hj
        fun q ↦ j.isImmersion.mfderiv_injective (by simp) q).toFiberBundle
      ContMDiff (J.prod 𝓘(ℝ, Fin (finrank ℝ E - 2 * finrank ℝ E' - 1) → ℝ))
        (J.prod 𝓘(ℝ, Fin (finrank ℝ F - 2 * finrank ℝ E' - 1) → ℝ)) ∞
        (fun p : TotalSpace (Fin (finrank ℝ E - 2 * finrank ℝ E' - 1) → ℝ)
            (fun q ↦ ConformalSymplecticNormal J D i q) ↦
          TotalSpace.mk' (Fin (finrank ℝ F - 2 * finrank ℝ E' - 1) → ℝ)
            (E := fun q ↦ ConformalSymplecticNormal J D' j q) p.proj (Ψ p.proj p.snd))) :
    ∃ C : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (j q),
      ContMDiff (J.prod 𝓘(ℝ, E)) (K.prod 𝓘(ℝ, F)) ∞
        (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦
          (⟨j p.proj, C p.proj p.snd⟩ : TangentBundle K N)) ∧
      ∀ q, C q ∈ normalDataSet D D' i j gN c Ψ q := by
  have : T2Space Q := i.isEmbedding.t2Space
  have : SecondCountableTopology Q := i.isEmbedding.isInducing.secondCountableTopology
  have : LocallyCompactSpace Q := Manifold.locallyCompact_of_finiteDimensional J
  have hloc := exists_local_mem_normalDataSet hD hD' i j hi hj gN c hC₀ hC₀c Ψ hΨ
  obtain ⟨C, hCs, hCm⟩ := exists_forall_contMDiffAt_inTangentCoordinates_forall_mem_of_local
    (convex_normalDataSet i j gN c Ψ) hloc
  refine ⟨C, fun p ↦ ?_, hCm⟩
  -- Smoothness in tangent coordinates gives smoothness on the pulled-back tangent bundle.
  exact ContMDiffAt.clm_apply_of_inCoordinates
    ((hCs p.proj).comp p (Bundle.contMDiff_proj _).contMDiffAt)
    ((Bundle.Pullback.contMDiff_lift (F := E) (E := TangentSpace I) i i.contMDiff).contMDiffAt)
    ((j.contMDiff.comp (Bundle.contMDiff_proj _)).contMDiffAt)

/-- **The isotropic neighbourhood theorem with a prescribed conformal symplectic normal map.** Let
`D` and `D'` be smooth contact structures on Hausdorff second-countable boundaryless manifolds `M`
and `N` of the same dimension, and let `i : Q → M` and `j : Q → N` be smooth embeddings of a
nonempty boundaryless manifold, isotropic for `D` and `D'`, with `i(Q)` closed. Let
`c q : T_(i q) M ⧸ D (i q) → T_(j q) N ⧸ D' (j q)` be injective linear maps of contact lines,
induced by a field `C₀` of linear maps along `i` and `j` that is smooth on the pulled-back tangent
bundle, and let `Ψ q` be linear maps between the conformal symplectic normal spaces of `i` and
`j` (`TauCeti.ConformalSymplecticNormal`), smooth as a map of the conformal symplectic normal
bundles (`TauCeti.conformalSymplecticNormalPrebundle`) and conformally symplectic for the
line-valued forms (`TauCeti.conformalSymplecticNormalForm`) through `c`. Then there is a partial
diffeomorphism `φ` from `M` to `N` whose source contains `i(Q)`, with `φ ∘ i = j`, whose
differential carries `D` onto `D'` at every point of its source, which induces `c` on contact
lines along `i(Q)` and which induces exactly `Ψ` on conformal symplectic normal spaces: it sends
every vector `u` of the Levi orthogonal of the tangent image of `i` to a vector of the Levi
orthogonal of the tangent image of `j` whose class is `Ψ q [u]`. The contact lines may be
nontrivial and `Q` need not be compact. -/
theorem exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_mk_eq_of_isHorizontalMap
    [I.Boundaryless] [J.Boundaryless] [K.Boundaryless] (hD : IsContactDistribution I ∞ D)
    (hD' : IsContactDistribution K ∞ D') (i : SmoothEmbedding J I ∞ Q M)
    (j : SmoothEmbedding J K ∞ Q N) (hic : IsClosed (range i)) (hi : IsHorizontalMap J D i)
    (hj : IsHorizontalMap J D' j) (hdim : finrank ℝ E = finrank ℝ F)
    (c : ∀ q, (TangentSpace I (i q) ⧸ D (i q)) →ₗ[ℝ] TangentSpace K (j q) ⧸ D' (j q))
    (hc : ∀ q, Injective (c q)) {C₀ : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (j q)}
    (hC₀ : ContMDiff (J.prod 𝓘(ℝ, E)) (K.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦
        (⟨j p.proj, C₀ p.proj p.snd⟩ : TangentBundle K N)))
    (hC₀c : ∀ q v, (D' (j q)).mkQ (C₀ q v) = c q ((D (i q)).mkQ v))
    (Ψ : ∀ q, ConformalSymplecticNormal J D i q →ₗ[ℝ] ConformalSymplecticNormal J D' j q)
    (hΨ : letI := (conformalSymplecticNormalPrebundle hD i.contMDiff hi
        fun q ↦ i.isImmersion.mfderiv_injective (by simp) q).totalSpaceTopology
      letI := (conformalSymplecticNormalPrebundle hD i.contMDiff hi
        fun q ↦ i.isImmersion.mfderiv_injective (by simp) q).toFiberBundle
      letI := (conformalSymplecticNormalPrebundle hD' j.contMDiff hj
        fun q ↦ j.isImmersion.mfderiv_injective (by simp) q).totalSpaceTopology
      letI := (conformalSymplecticNormalPrebundle hD' j.contMDiff hj
        fun q ↦ j.isImmersion.mfderiv_injective (by simp) q).toFiberBundle
      ContMDiff (J.prod 𝓘(ℝ, Fin (finrank ℝ E - 2 * finrank ℝ E' - 1) → ℝ))
        (J.prod 𝓘(ℝ, Fin (finrank ℝ F - 2 * finrank ℝ E' - 1) → ℝ)) ∞
        (fun p : TotalSpace (Fin (finrank ℝ E - 2 * finrank ℝ E' - 1) → ℝ)
            (fun q ↦ ConformalSymplecticNormal J D i q) ↦
          TotalSpace.mk' (Fin (finrank ℝ F - 2 * finrank ℝ E' - 1) → ℝ)
            (E := fun q ↦ ConformalSymplecticNormal J D' j q) p.proj (Ψ p.proj p.snd)))
    (hΨω : ∀ q a b, conformalSymplecticNormalForm J D' j q (Ψ q a) (Ψ q b) =
      c q (conformalSymplecticNormalForm J D i q a b)) :
    ∃ φ : PartialDiffeomorph I K M N ∞, range i ⊆ φ.source ∧ ⇑φ ∘ i = j ∧
      (∀ x ∈ φ.source, (D x).map (mfderiv I K φ x).toLinearMap = D' (φ x)) ∧
      (∀ q v, (D' (j q)).mkQ (mfderiv I K φ (i q) v) = c q ((D (i q)).mkQ v)) ∧
      ∀ q (u : ((LinearMap.range (mfderiv J I i q).toLinearMap).comap
          (D (i q)).subtype).orthogonalBilin (distributionLeviForm D (i q))),
        ∃ a : ((LinearMap.range (mfderiv J K j q).toLinearMap).comap
            (D' (j q)).subtype).orthogonalBilin (distributionLeviForm D' (j q)),
          ((a : D' (j q)) : TangentSpace K (j q)) =
              mfderiv I K φ (i q) ((u : D (i q)) : TangentSpace I (i q)) ∧
            Submodule.Quotient.mk a = Ψ q (Submodule.Quotient.mk u) := by
  have : LocallyCompactSpace G := K.locallyCompactSpace
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace G N
  obtain ⟨gN⟩ := nonempty_contMDiffRiemannianMetric (IB := K) (n := ⊤) (F := F)
    (E := fun y : N ↦ TangentSpace K y)
  obtain ⟨C, hC, hCm⟩ :=
    exists_contMDiff_mem_normalDataSet hD hD' i j hi hj gN c hC₀ hC₀c Ψ hΨ
  obtain ⟨φ, hsrc, hφi, hφD, hφc, hφΨ⟩ :=
    exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_mfderiv_apply_eq_add_of_isHorizontalMap hD hD'
      i j hic hi hj hdim c hc hC (fun q v ↦ (hCm q).1 v)
      (fun q _ hv ↦ mem_leviOrthogonal_of_mem_normalDataSet hD' hj (hCm q) hv)
      (fun q v w hv hw hvL hwL ↦
        distributionLeviForm_of_mem_normalDataSet hD' hj (hΨω q) (hCm q) v w hv hw hvL hwL)
      (fun q t ↦ exists_apply_mfderiv_eq_of_mem_normalDataSet hD hi (hCm q) t)
  refine ⟨φ, hsrc, hφi, hφD, hφc, fun q u ↦ ?_⟩
  have hu : ((u : D (i q)) : TangentSpace I (i q)) ∈ leviOrthogonal J D i q := by
    rw [← map_subtype_orthogonalBilin_eq_leviOrthogonal]
    exact ⟨u, u.property, rfl⟩
  obtain ⟨t, ht⟩ := hφΨ q _ hu
  rw [ht]
  exact exists_mk_eq_of_mem_normalDataSet hD' hj (hCm q) u

end Theorem

end SmoothEmbedding

end TauCeti
