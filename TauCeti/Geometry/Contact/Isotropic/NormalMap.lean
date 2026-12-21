/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.ConformalSymplecticNormal.Lift
public import TauCeti.Geometry.Contact.Isotropic.Distribution
public import TauCeti.Geometry.Manifold.Distribution.Quotient.Pullback
public import TauCeti.Topology.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.PartitionOfUnity.TangentCoordinates
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# The isotropic neighbourhood theorem with a prescribed conformal symplectic normal map

Let `D` and `D'` be contact structures on manifolds `M` and `N` of the same dimension, and let
`i : Q → M` and `j : Q → N` be smooth embeddings, isotropic for `D` and `D'`, with `i(Q)` closed.
Their normal data are the contact lines `TM ⧸ D` and `TN ⧸ D'` along `Q`, the smooth line
bundles `i^* (TM ⧸ D)` and `j^* (TN ⧸ D')` (`TauCeti.IsContactDistribution.pullbackContactLine`),
and the conformal symplectic normal bundles `CSN(i)` and `CSN(j)`, with fibres
`(T_q Q)^⊥ ⧸ T_q Q`, where `(T_q Q)^⊥` is the Levi orthogonal of the tangent image
(`TauCeti.ConformalSymplecticNormal`, `TauCeti.conformalSymplecticNormalPrebundle`). This file
proves the isotropic neighbourhood theorem with these normal data prescribed. Let
`c : i^* (TM ⧸ D) → j^* (TN ⧸ D')` be a smooth injective bundle map of contact lines, and let
`Ψ : CSN(i) → CSN(j)` be a smooth bundle map which is conformally symplectic for the line-valued
forms through `c`. Then there is a contactomorphism `φ` between neighbourhoods of `i(Q)` and
`j(Q)` with `φ ∘ i = j` which induces `c` on contact lines and exactly `Ψ` on conformal symplectic
normal spaces. The contact lines may be nontrivial and `Q` need not be compact.

The isotropic neighbourhood theorem for first-order data, in
`TauCeti.Geometry.Contact.Isotropic.Distribution`, realizes the normal map of a smooth field `C` of
linear maps `T_(i q) M → T_(j q) N` which induces `c` on contact lines and is conformal on the Levi
orthogonals. The work here is to lift `c` and `Ψ` to such a field.

* **Lifting `c`.** A smooth bundle map of contact lines is induced by a smooth field `C₀` of
  linear maps `T_(i q) M → T_(j q) N`
  (`TauCeti.IsContMDiffDistribution.exists_contMDiff_mkQ_apply_eq`, in
  `TauCeti.Geometry.Manifold.Distribution.Quotient.Pullback`); `C₀` may be arbitrary on the Levi
  orthogonals.

* **Normal representatives.** For a smooth metric `gN` on `N`, the `gN`-normal parts of the
  representatives of the classes of `CSN(j)` are smooth representatives of these classes
  (`TauCeti.SmoothEmbedding.conformalSymplecticNormalLift`, in
  `TauCeti.Geometry.Contact.ConformalSymplecticNormal.Lift`). A vector differing from such a
  normal representative by a tangent vector of `j` is again a representative of the class
  (`TauCeti.SmoothEmbedding.exists_mk_eq_of_sub_conformalSymplecticNormalLift_mem_range`).
* **Admissible fields.** The linear maps `A` which induce `c` on contact lines and send every
  vector `u` of the Levi orthogonal of `i` to the normal representative of `Ψ [u]` up to a tangent
  vector of `j` form a convex set at each point. Every such map carries the Levi orthogonal of `i`
  into that of `j`, the tangent image of `i` into that of `j`, and `[u]` to `Ψ [u]`; when `Ψ` is
  conformally symplectic it carries the Levi form of `D` on the Levi orthogonal to that of `D'`.
* **Local lifts.** Near each point, the quotient of `i^* TM` by the Levi orthogonals has a smooth
  linear lift, which gives a smooth retraction `R` of `T_(i q) M` onto the Levi orthogonal
  (`TauCeti.HasLocalContMDiffSubbundleFrames.exists_contMDiffAt_retraction`). The
  field `C₀ - C₀ ∘ R + ℓ ∘ Ψ ∘ [·] ∘ R`, with `ℓ` the normal representatives, is admissible and
  smooth there. A partition of unity glues these local fields into a global smooth admissible
  field, to which the theorem for first-order data applies.

## Main definitions

* `TauCeti.IsContactDistribution.pullbackContactLine`: the contact line `f^* (TM ⧸ D)` along a
  smooth map `f`.

## Main results

The theorem is in the namespace `TauCeti.SmoothEmbedding`.

* `exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_mk_eq_of_isHorizontalMap`: the isotropic
  neighbourhood theorem, inducing a prescribed map of contact lines and a prescribed conformal
  symplectic normal map.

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
      rw [add_apply, smul_apply, smul_apply]
      linear_combination (norm := module)
        hab • conformalSymplecticNormalLift D' j gN q (Ψ q (Submodule.Quotient.mk u))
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
  have htO :=
    hi.mfderiv_mem_orthogonalBilin hD (by simp) (i.contMDiff.contMDiffAt.of_le (by simp)) t
  obtain ⟨t', ht'⟩ := hA.2 ⟨_, htO⟩
  have h0 : (Submodule.Quotient.mk ⟨_, htO⟩ : ConformalSymplecticNormal J D i q) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 ⟨t, rfl⟩
  rw [h0, map_zero, map_zero, sub_zero] at ht'
  exact ⟨t', ht'.symm⟩

/-- A map of `normalDataSet` carries the Levi orthogonal of `i` into that of `j`. -/
private theorem mem_leviOrthogonal_of_mem_normalDataSet (hD' : IsContactDistribution K ∞ D')
    (hj : IsHorizontalMap J D' j) (hA : A ∈ normalDataSet D D' i j gN c Ψ q)
    {v : TangentSpace I (i q)} (hv : v ∈ leviOrthogonal J D i q) :
    A v ∈ leviOrthogonal J D' j q := by
  obtain ⟨a, ha, -⟩ := exists_mk_eq_of_mem_normalDataSet hD' hj hA
    ⟨⟨v, leviOrthogonal_le hv⟩, (mk_mem_orthogonalBilin_iff _).2 hv⟩ (t := 0)
  rw [map_zero, add_zero] at ha
  exact ha ▸ coe_mem_leviOrthogonal a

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
  obtain ⟨a, ha, hau⟩ := exists_mk_eq_of_mem_normalDataSet hD' hj hA
    ⟨v, (mk_mem_orthogonalBilin_iff v.property).2 hvL⟩ (t := 0)
  obtain ⟨b, hb, hbu⟩ := exists_mk_eq_of_mem_normalDataSet hD' hj hA
    ⟨w, (mk_mem_orthogonalBilin_iff w.property).2 hwL⟩ (t := 0)
  rw [map_zero, add_zero] at ha hb
  have hav : (⟨A v, hv⟩ : D' (j q)) = a := Subtype.ext ha.symm
  have hbw : (⟨A w, hw⟩ : D' (j q)) = b := Subtype.ext hb.symm
  rw [hav, hbw, ← conformalSymplecticNormalForm_mk, hau, hbu, hΨ, conformalSymplecticNormalForm_mk]

end Data

/-! ### The contact line along a map -/

section ContactLine

variable [Nonempty Q] {P : Type*} [FunLike P Q M] [ContinuousMapClass P Q M] {f : P}

/-- The **contact line along a map** `f : Q → M` from a nonempty manifold: the pullback
`f^* (TM ⧸ D)` of the contact line of a smooth contact structure `D`, a smooth line bundle over `Q`
with fibres `T_(f q) M ⧸ D (f q)` (`TauCeti.IsContMDiffDistribution.pullbackQuotientPrebundle`).
For an isotropic embedding it carries, with the conformal symplectic normal bundle, the normal
data of the isotropic neighbourhood theorem. -/
abbrev _root_.TauCeti.IsContactDistribution.pullbackContactLine (hD : IsContactDistribution I ∞ D)
    (hf : ContMDiff J I ∞ f) :
    VectorPrebundle ℝ (Fin 1 → ℝ) fun q ↦ TangentSpace I (f q) ⧸ D (f q) :=
  haveI : Nonempty M := ⟨f (Classical.arbitrary Q)⟩
  haveI : IsManifold I (∞ + 1) M := .of_le (n := ∞) (by simp)
  hD.isContMDiffDistribution.pullbackQuotientPrebundle hf hD.finrank_sub_one_add_one

end ContactLine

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
        (∀ q, ∀ v ∈ leviOrthogonal J D i q, R q v = v) ∧
        ∀ p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)), p.proj ∈ U →
          ContMDiffAt (J.prod 𝓘(ℝ, E)) (J.prod 𝓘(ℝ, E)) ∞
            (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦
              TotalSpace.mk' E (E := (i : Q → M) *ᵖ (TangentSpace I)) p.proj
                (R p.proj p.snd)) p := by
  have := Bundle.Pullback.contMDiffVectorBundle (n := ∞) (F := E) (E := TangentSpace I)
    (IB := I) (IB' := J) i.contMDiff
  -- The Levi orthogonals, typed as subspaces of the fibres of `i^* TM`, a smooth subbundle with
  -- smooth local retractions onto it.
  let V (q : Q) : Submodule ℝ (((i : Q → M) *ᵖ (TangentSpace I)) q) := leviOrthogonal J D i q
  have hV : HasLocalContMDiffSubbundleFrames (E := (i : Q → M) *ᵖ (TangentSpace I)) J ∞ E
      (Fin (finrank ℝ E - (finrank ℝ E' + 1))) V :=
    hasLocalContMDiffSubbundleFrames_leviOrthogonal hD i.contMDiff hi
      fun q ↦ i.isImmersion.mfderiv_injective (by simp) q
  exact hV.exists_contMDiffAt_retraction q₀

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
/-- The underlying tangent vector of `leviProj D i q v` is the projection of `v` onto the Levi
orthogonal: the two restrictions of the codomain do not change it. -/
private theorem coe_leviProj (i : SmoothEmbedding J I ∞ Q M) (q : Q) (v : TangentSpace I (i q)) :
    ((leviProj D i q v : D (i q)) : TangentSpace I (i q)) =
      ((leviOrthogonal J D i q).projectionOnto _
        (Classical.choose_spec (leviOrthogonal J D i q).exists_isCompl) v :
          TangentSpace I (i q)) :=
  (rfl)

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ Q] [SecondCountableTopology M]
  [SecondCountableTopology N] [T2Space M] [T2Space N] [Nonempty Q] in
/-- On the Levi orthogonal, `leviProj` is the identity. -/
private theorem coe_leviProj_of_mem (i : SmoothEmbedding J I ∞ Q M) {q : Q}
    {v : TangentSpace I (i q)} (hv : v ∈ leviOrthogonal J D i q) :
    ((leviProj D i q v : D (i q)) : TangentSpace I (i q)) = v := by
  rw [coe_leviProj, Submodule.projectionOnto_apply_of_mem_left _ hv]

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ Q] [SecondCountableTopology M]
  [SecondCountableTopology N] [T2Space M] [T2Space N] [Nonempty Q] in
/-- On the Levi orthogonal, `leviProj` sends the underlying vector of `u` back to `u`. -/
private theorem leviProj_coe (i : SmoothEmbedding J I ∞ Q M) {q : Q}
    (u : ((LinearMap.range (mfderiv J I i q).toLinearMap).comap (D (i q)).subtype).orthogonalBilin
      (distributionLeviForm D (i q))) :
    leviProj D i q ((u : D (i q)) : TangentSpace I (i q)) = u := by
  exact Subtype.ext (Subtype.ext (coe_leviProj_of_mem i (coe_mem_leviOrthogonal u)))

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
  have hproj : ContMDiffAt (J.prod 𝓘(ℝ, E)) J ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦ p.proj) p₀ :=
    (Bundle.contMDiff_proj _).contMDiffAt
  refine (contMDiffAt_totalSpace_conformalSymplecticNormal_iff hD i.contMDiff hi
    fun q ↦ i.isImmersion.mfderiv_injective (by simp) q).2
      ⟨hproj, fun p ↦ leviProj D i p.proj (R p.proj p.snd), ?_, .of_forall fun _ ↦ rfl⟩
  -- Near `p₀` the projections `leviProj (R v)` are the vectors `R v`, smooth in `TM`.
  refine ((Bundle.Pullback.contMDiffAt_iff i i.contMDiff.contMDiffAt).1
    hR).2.congr_of_eventuallyEq ?_
  filter_upwards [hproj.continuousAt.preimage_mem_nhds (hU.mem_nhds hp₀)] with p hp
  rw [coe_leviProj_of_mem i (hRL p.proj hp p.snd), Bundle.Pullback.lift_mk]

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
  · simp only [A, add_apply, sub_apply,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      Submodule.mkQ_apply, hRid q _ (coe_mem_leviOrthogonal u), leviProj_coe, sub_self,
      zero_add]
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
smooth as a bundle map `i^* (TM ⧸ D) → j^* (TN ⧸ D')` of the contact lines along `i` and `j`
(`TauCeti.IsContactDistribution.pullbackContactLine`). Let `Ψ q` be linear maps between the
conformal symplectic normal spaces of `i` and `j` (`TauCeti.ConformalSymplecticNormal`), smooth as
a map of the conformal symplectic normal bundles (`TauCeti.conformalSymplecticNormalPrebundle`)
and conformally symplectic for the line-valued forms (`TauCeti.conformalSymplecticNormalForm`)
through `c`. Then there is a partial diffeomorphism `φ` from `M` to `N` whose source contains
`i(Q)`, with `φ ∘ i = j`, whose differential carries `D` onto `D'` at every point of its source,
which induces `c` on contact lines along `i(Q)` and which induces exactly `Ψ` on conformal
symplectic normal spaces: it sends every vector `u` of the Levi orthogonal of the tangent image of
`i` to a vector of the Levi orthogonal of the tangent image of `j` whose class is `Ψ q [u]`. The
contact lines may be nontrivial and `Q` need not be compact. -/
theorem exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_mk_eq_of_isHorizontalMap
    [I.Boundaryless] [J.Boundaryless] [K.Boundaryless] (hD : IsContactDistribution I ∞ D)
    (hD' : IsContactDistribution K ∞ D') (i : SmoothEmbedding J I ∞ Q M)
    (j : SmoothEmbedding J K ∞ Q N) (hic : IsClosed (range i)) (hi : IsHorizontalMap J D i)
    (hj : IsHorizontalMap J D' j) (hdim : finrank ℝ E = finrank ℝ F)
    (c : ∀ q, (TangentSpace I (i q) ⧸ D (i q)) →ₗ[ℝ] TangentSpace K (j q) ⧸ D' (j q))
    (hc : ∀ q, Injective (c q))
    (hcs : letI := (hD.pullbackContactLine i.contMDiff).totalSpaceTopology
      letI := (hD.pullbackContactLine i.contMDiff).toFiberBundle
      letI := (hD'.pullbackContactLine j.contMDiff).totalSpaceTopology
      letI := (hD'.pullbackContactLine j.contMDiff).toFiberBundle
      ContMDiff (J.prod 𝓘(ℝ, Fin 1 → ℝ)) (J.prod 𝓘(ℝ, Fin 1 → ℝ)) ∞
        (fun p : TotalSpace (Fin 1 → ℝ) (fun q ↦ TangentSpace I (i q) ⧸ D (i q)) ↦
          TotalSpace.mk' (Fin 1 → ℝ) (E := fun q ↦ TangentSpace K (j q) ⧸ D' (j q)) p.proj
            (c p.proj p.snd)))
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
  have : T2Space Q := i.isEmbedding.t2Space
  have : SecondCountableTopology Q := i.isEmbedding.isInducing.secondCountableTopology
  have : LocallyCompactSpace Q := Manifold.locallyCompact_of_finiteDimensional J
  have : Nonempty M := ⟨i (Classical.arbitrary Q)⟩
  have : Nonempty N := ⟨j (Classical.arbitrary Q)⟩
  -- A smooth field of linear maps inducing the map `c` of contact lines.
  obtain ⟨C₀, hC₀, hC₀c⟩ := hD.isContMDiffDistribution.exists_contMDiff_mkQ_apply_eq
    hD'.isContMDiffDistribution i.contMDiff j.contMDiff hD.finrank_sub_one_add_one
    hD'.finrank_sub_one_add_one c hcs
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
  obtain ⟨t, ht⟩ := hφΨ q _ (coe_mem_leviOrthogonal u)
  rw [ht]
  exact exists_mk_eq_of_mem_normalDataSet hD' hj (hCm q) u

end Theorem

end SmoothEmbedding

end TauCeti
