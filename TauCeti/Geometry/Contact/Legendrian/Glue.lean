/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Isotropic
public import TauCeti.Geometry.Contact.PrescribedDerivative.Distribution
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Contact.Levi
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Gluing contact neighbourhood germs along a Legendrian submanifold

Let `ξ` and `ξ'` be smooth contact structures on manifolds `M` and `N` of dimension `2 n + 1`,
given by their hyperplanes alone, so that the contact lines `TM ⧸ ξ` and `TN ⧸ ξ'` may be
nontrivial. Let `i : Q → M` be a Legendrian embedding and `g : Q → N` a Legendrian immersion
inducing the topology of `Q`, and fix linear maps `c q : T_{i q} M ⧸ ξ (i q) → T_{g q} N ⧸ ξ' (g q)`
of contact lines along `Q`. This file proves a local-to-global principle for contact neighbourhood
germs (`exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_of_isLegendrianImmersion`, in the
namespace `TauCeti.SmoothEmbedding`): if every point of `Q` has an open neighbourhood `U` over
which `g` extends to a partial diffeomorphism `φ_U` from a neighbourhood of `i(U)`, whose
differential carries `ξ` onto `ξ'` and induces `c` on contact lines along `i(U)`, then `g` extends
to one partial diffeomorphism `φ` from a neighbourhood of all of `i(Q)` whose differential carries
`ξ` onto `ξ'`. Neither `Q` nor the neighbourhoods need be compact.

**First-order data form an affine space.** By the neighbourhood theorem with prescribed first-order
data (`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_map_mfderiv_eq`), it suffices to
build linear isomorphisms `A q : T_{i q} M → T_{g q} N`, smooth in tangent coordinates, with
`A q ∘ d i_q = d g_q`, carrying `ξ (i q)` into `ξ' (g q)`, inducing `c q` on contact lines and
carrying the Levi form of `ξ` to that of `ξ'` through `c q`. Along Legendrian submanifolds these
conditions are affine in `A q`, although the Levi condition is quadratic. If `A₀` and `A₁` satisfy
them, then for `w ∈ ξ (i q)` the difference `A₁ w - A₀ w` lies in `ξ' (g q)` and is Levi-orthogonal
to the tangent image `d g_q (T_q Q)`, since `A₀` and `A₁` agree on `d i_q (T_q Q)` and carry the
Levi form in the same way. The tangent image of the Legendrian immersion `g` is maximal isotropic
(`TauCeti.IsLegendrianImmersion.mem_range_mfderiv_of_distributionLeviForm_eq_zero`), so
`A₁ - A₀` maps `ξ (i q)` into `d g_q (T_q Q)`, on which the Levi form of `ξ'` vanishes. Expanding
the Levi form of `ξ'` on `A₀ + t (A₁ - A₀)`, the quadratic term in `t` vanishes, and the linear term
vanishes because it does at `t = 1`. So the admissible data at each point form a convex set, and
the local data `A_U = dφ_U ∘ d i` glue by a smooth partition of unity on `Q`. Admissible data are
automatically invertible: a vector killed by `A q` lies in `ξ (i q)`, as `c q` is injective, and is
Levi-orthogonal to `d i_q (T_q Q)`, so it lies in this maximal isotropic tangent image, on which
`A q` is the injective `d g_q`; and `T_{i q} M` and `T_{g q} N` both have dimension `2 n + 1`.

The resulting `φ` is not claimed to induce `c` on contact lines along `i(Q)`, since the
neighbourhood theorem with prescribed first-order data does not control the differential of `φ`
along `i(Q)`. For a Legendrian embedding whose contact line is nontrivial, local germs over the
open sets of `Q` on which the contact line is trivial are given by the neighbourhood theorem for
trivial contact lines
(`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_kerDistribution_eq_contactization`), with the
one-jet space of the open set as source.

## Main results

* `exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_of_isLegendrianImmersion`, in the namespace
  `TauCeti.SmoothEmbedding`: contact neighbourhood germs of a Legendrian embedding which induce the
  same map of contact lines glue to a global contact neighbourhood germ.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 2.5 (neighbourhoods of Legendrian submanifolds).
-/

public section

noncomputable section

open Set Function Module Filter
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E F E' H G H' M N Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {K : ModelWithCorners ℝ F G} {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  [TopologicalSpace Q] [ChartedSpace H' Q]
  [IsManifold I ∞ M] [IsManifold K ∞ N] [IsManifold J ∞ Q]
  {ξ : Π x : M, Submodule ℝ (TangentSpace I x)} {ξ' : Π y : N, Submodule ℝ (TangentSpace K y)}
  {i : Q → M} {g : Q → N}

variable (J ξ ξ' i g) in
/-- The admissible first-order data at `q` along `i` and `g` for the map of contact lines `c q`:
the linear maps `A : T_{i q} M → T_{g q} N` with `A ∘ d i_q = d g_q`, inducing `c q` on contact
lines, and carrying the Levi form of `ξ` to that of `ξ'` through `c q`. -/
private def legendrianDataSet
    (c : ∀ q, (TangentSpace I (i q) ⧸ ξ (i q)) →ₗ[ℝ] TangentSpace K (g q) ⧸ ξ' (g q)) (q : Q) :
    Set (TangentSpace I (i q) →L[ℝ] TangentSpace K (g q)) :=
  {A | A.comp (mfderiv J I i q) = mfderiv J K g q ∧
    (∀ v, (ξ' (g q)).mkQ (A v) = c q ((ξ (i q)).mkQ v)) ∧
    ∀ (u v : ξ (i q)) (hu : A u ∈ ξ' (g q)) (hv : A v ∈ ξ' (g q)),
      distributionLeviForm ξ' (g q) ⟨A u, hu⟩ ⟨A v, hv⟩ = c q (distributionLeviForm ξ (i q) u v)}

variable {c : ∀ q, (TangentSpace I (i q) ⧸ ξ (i q)) →ₗ[ℝ] TangentSpace K (g q) ⧸ ξ' (g q)}
  {q : Q} {A : TangentSpace I (i q) →L[ℝ] TangentSpace K (g q)}

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ Q] in
/-- Admissible data carry the contact hyperplane into the contact hyperplane. -/
private theorem apply_mem_of_mem_legendrianDataSet (hA : A ∈ legendrianDataSet J ξ ξ' i g c q)
    {u : TangentSpace I (i q)} (hu : u ∈ ξ (i q)) : A u ∈ ξ' (g q) := by
  have h := hA.2.1 u
  have h0 : (ξ (i q)).mkQ u = 0 := (Submodule.Quotient.mk_eq_zero _).2 hu
  rwa [h0, map_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h

omit [FiniteDimensional ℝ E'] in
/-- **The difference of two admissible data is tangential.** If `A₀` and `A₁` are admissible at
`q` and `g` is a Legendrian immersion, then `A₁ - A₀` maps the contact hyperplane `ξ (i q)` into
the tangent image `d g_q (T_q Q)`. -/
private theorem sub_apply_mem_range_mfderiv (hi : IsHorizontalMap J ξ i)
    (hg : IsLegendrianImmersion J ξ' g) {A₀ A₁ : TangentSpace I (i q) →L[ℝ] TangentSpace K (g q)}
    (hA₀ : A₀ ∈ legendrianDataSet J ξ ξ' i g c q) (hA₁ : A₁ ∈ legendrianDataSet J ξ ξ' i g c q)
    (w : ξ (i q)) :
    A₁ w - A₀ w ∈ LinearMap.range (mfderiv J K g q).toLinearMap := by
  have : IsManifold J 2 Q := .of_le (n := ∞) (by simp)
  have h₀ := apply_mem_of_mem_legendrianDataSet hA₀ w.property
  have h₁ := apply_mem_of_mem_legendrianDataSet hA₁ w.property
  refine hg.mem_range_mfderiv_of_distributionLeviForm_eq_zero (a := ⟨_, sub_mem h₁ h₀⟩) fun u ↦ ?_
  -- On the tangent image of `i`, both data are `d g_q`.
  have hdi : mfderiv J I i q u ∈ ξ (i q) := hi.mfderiv_mem q u
  have hu₀ : (⟨mfderiv J K g q u, hg.isHorizontalMap.mfderiv_mem q u⟩ : ξ' (g q)) =
      ⟨A₀ (mfderiv J I i q u), apply_mem_of_mem_legendrianDataSet hA₀ hdi⟩ :=
    Subtype.ext (by
      rw [Submodule.coe_mk, Submodule.coe_mk, ← hA₀.1, ContinuousLinearMap.comp_apply])
  have hu₁ : (⟨mfderiv J K g q u, hg.isHorizontalMap.mfderiv_mem q u⟩ : ξ' (g q)) =
      ⟨A₁ (mfderiv J I i q u), apply_mem_of_mem_legendrianDataSet hA₁ hdi⟩ :=
    Subtype.ext (by
      rw [Submodule.coe_mk, Submodule.coe_mk, ← hA₁.1, ContinuousLinearMap.comp_apply])
  have hsub : (⟨A₁ w - A₀ w, sub_mem h₁ h₀⟩ : ξ' (g q)) = ⟨A₁ w, h₁⟩ - ⟨A₀ w, h₀⟩ := rfl
  rw [hsub, map_sub, LinearMap.sub_apply]
  nth_rw 1 [hu₁]
  rw [hu₀, hA₁.2.2 w ⟨_, hdi⟩, hA₀.2.2 w ⟨_, hdi⟩, sub_self]

omit [FiniteDimensional ℝ E'] in
/-- **Admissible data form a convex set.** Along a horizontal map `i` and a Legendrian immersion
`g`, the conditions on first-order data are affine: the quadratic term of the Levi condition
vanishes, because the difference of two admissible data takes values in the isotropic tangent image
of `g`. -/
private theorem convex_legendrianDataSet (hi : IsHorizontalMap J ξ i)
    (hg : IsLegendrianImmersion J ξ' g) (q : Q) : Convex ℝ (legendrianDataSet J ξ ξ' i g c q) := by
  have : IsManifold K (1 + 1) N := .of_le (n := ∞) (by simp)
  have : IsManifold J 2 Q := .of_le (n := ∞) (by simp)
  intro A₀ hA₀ A₁ hA₁ a b _ _ hab
  obtain rfl : a = 1 - b := by linarith
  refine ⟨?_, fun v ↦ ?_, fun u v hu hv ↦ ?_⟩
  · rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, ContinuousLinearMap.smul_comp,
      hA₀.1, hA₁.1, ← add_smul, sub_add_cancel, one_smul]
  · rw [add_apply, smul_apply, smul_apply, map_add, map_smul, map_smul, hA₀.2.1, hA₁.2.1,
      ← add_smul, sub_add_cancel, one_smul]
  -- Write `A u = A₀ u + b (A₁ u - A₀ u)`, with `A₁ u - A₀ u` in the tangent image of `g`.
  have : Nonempty N := ⟨g q⟩
  have hD := hg.isContactDistribution
  have hfk := hD.finrank_sub_one_add_one
  have hiso : ∀ k k', distributionLeviForm ξ' (g q) ⟨_, hg.isHorizontalMap.mfderiv_mem q k⟩
      ⟨_, hg.isHorizontalMap.mfderiv_mem q k'⟩ = 0 :=
    hg.isHorizontalMap.distributionLeviForm_eq_zero hD.isContMDiffDistribution hfk le_rfl
      ((hg.isImmersion.contMDiff q).of_le (by simp))
  have hm₀ (w : ξ (i q)) := apply_mem_of_mem_legendrianDataSet hA₀ w.property
  have hm₁ (w : ξ (i q)) := apply_mem_of_mem_legendrianDataSet hA₁ w.property
  obtain ⟨k, hk⟩ := sub_apply_mem_range_mfderiv hi hg hA₀ hA₁ u
  obtain ⟨k', hk'⟩ := sub_apply_mem_range_mfderiv hi hg hA₀ hA₁ v
  rw [ContinuousLinearMap.coe_coe] at hk hk'
  set x : ξ' (g q) := ⟨A₀ u, hm₀ u⟩
  set x' : ξ' (g q) := ⟨A₀ v, hm₀ v⟩
  set y : ξ' (g q) := ⟨_, hg.isHorizontalMap.mfderiv_mem q k⟩
  set y' : ξ' (g q) := ⟨_, hg.isHorizontalMap.mfderiv_mem q k'⟩
  have hA₁u : (⟨A₁ u, hm₁ u⟩ : ξ' (g q)) = x + y :=
    Subtype.ext (by simp only [Submodule.coe_add, x, y]; rw [hk]; abel)
  have hA₁v : (⟨A₁ v, hm₁ v⟩ : ξ' (g q)) = x' + y' :=
    Subtype.ext (by simp only [Submodule.coe_add, x', y']; rw [hk']; abel)
  have hcomb (w : TangentSpace I (i q)) :
      ((1 - b) • A₀ + b • A₁) w = A₀ w + b • (A₁ w - A₀ w) := by
    rw [add_apply, smul_apply, smul_apply]
    module
  have hAu : (⟨((1 - b) • A₀ + b • A₁) u, hu⟩ : ξ' (g q)) = x + b • y :=
    Subtype.ext (by simp only [Submodule.coe_add, Submodule.coe_smul, x, y]; rw [hcomb, hk])
  have hAv : (⟨((1 - b) • A₀ + b • A₁) v, hv⟩ : ξ' (g q)) = x' + b • y' :=
    Subtype.ext (by simp only [Submodule.coe_add, Submodule.coe_smul, x', y']; rw [hcomb, hk'])
  -- The Levi condition for `A₁` makes the linear term vanish; the quadratic term vanishes.
  have hyy : distributionLeviForm ξ' (g q) y y' = 0 := hiso k k'
  have h₁ := hA₁.2.2 u v (hm₁ u) (hm₁ v)
  rw [hA₁u, hA₁v, ← hA₀.2.2 u v (hm₀ u) (hm₀ v)] at h₁
  simp only [map_add, LinearMap.add_apply, hyy, add_zero, add_assoc] at h₁
  rw [hAu, hAv, ← hA₀.2.2 u v (hm₀ u) (hm₀ v)]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hyy, smul_zero,
    add_zero]
  rw [add_assoc, ← smul_add, add_eq_left.1 h₁, smul_zero, add_zero]

omit [FiniteDimensional ℝ E'] in
/-- **Admissible data are injective.** Along a Legendrian immersion `i` and an immersion `g`, if
`c q` is injective then every admissible `A` at `q` is injective: a vector killed by `A` lies in
the contact hyperplane and is Levi-orthogonal to the maximal isotropic tangent image of `i`. -/
private theorem injective_of_mem_legendrianDataSet (hi : IsLegendrianImmersion J ξ i)
    (hg : Injective (mfderiv J K g q)) (hc : Injective (c q))
    (hA : A ∈ legendrianDataSet J ξ ξ' i g c q) : Injective A := by
  have : IsManifold J 2 Q := .of_le (n := ∞) (by simp)
  refine (injective_iff_map_eq_zero A).2 fun v hv ↦ ?_
  have hvξ : v ∈ ξ (i q) := by
    have h := hA.2.1 v
    rw [hv, map_zero, ← map_zero (c q)] at h
    exact (Submodule.Quotient.mk_eq_zero _).1 (hc h.symm)
  have hdi (u : TangentSpace J q) : mfderiv J I i q u ∈ ξ (i q) :=
    hi.isHorizontalMap.mfderiv_mem q u
  have hAv : A v ∈ ξ' (g q) := by rw [hv]; exact zero_mem _
  have hv0 : (⟨A v, hAv⟩ : ξ' (g q)) = 0 := Subtype.ext hv
  -- `v` is Levi-orthogonal to the tangent image of `i`, so it lies in it.
  obtain ⟨k, hk⟩ := hi.mem_range_mfderiv_of_distributionLeviForm_eq_zero (a := ⟨v, hvξ⟩)
    fun u ↦ hc <| by
      rw [map_zero, ← hA.2.2 ⟨v, hvξ⟩ ⟨_, hdi u⟩ hAv
        (apply_mem_of_mem_legendrianDataSet hA (hdi u)), hv0, map_zero, LinearMap.zero_apply]
  rw [ContinuousLinearMap.coe_coe, Submodule.coe_mk] at hk
  have hgk : mfderiv J K g q k = 0 := by
    rw [← hA.1, ContinuousLinearMap.comp_apply, hk, hv]
  rw [← hk, (injective_iff_map_eq_zero _).1 hg k hgk, map_zero]

omit [FiniteDimensional ℝ E'] in
/-- **Admissible data are invertible.** Along a Legendrian immersion `i` and a Legendrian
immersion `g`, if `c q` is injective then every admissible `A` at `q` is a linear isomorphism, the
two tangent spaces having the same dimension `2 n + 1`. -/
private theorem isInvertible_of_mem_legendrianDataSet (hi : IsLegendrianImmersion J ξ i)
    (hg : IsLegendrianImmersion J ξ' g) (hc : Injective (c q))
    (hA : A ∈ legendrianDataSet J ξ ξ' i g c q) : A.IsInvertible := by
  have hinj := injective_of_mem_legendrianDataSet hi
    (hg.isImmersion.mfderiv_injective (by simp) q) hc hA
  have hdim : finrank ℝ (TangentSpace I (i q)) = finrank ℝ (TangentSpace K (g q)) := by
    rw [finrank_tangentSpace, finrank_tangentSpace, ← hi.two_mul_finrank_add_one,
      ← hg.two_mul_finrank_add_one]
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := A.toLinearMap)).1 hinj
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv, rfl⟩

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ Q] in
/-- If `c q` is injective, an admissible `A` at `q` has `ξ (i q)` as the preimage of
`ξ' (g q)`. -/
private theorem eq_comap_of_mem_legendrianDataSet (hc : Injective (c q))
    (hA : A ∈ legendrianDataSet J ξ ξ' i g c q) :
    ξ (i q) = (ξ' (g q)).comap A.toLinearMap := by
  ext v
  refine ⟨apply_mem_of_mem_legendrianDataSet hA, fun hv ↦ ?_⟩
  have h := hA.2.1 v
  rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero (ξ' (g q)) (x := A v)).2 hv,
    ← map_zero (c q)] at h
  exact (Submodule.Quotient.mk_eq_zero _).1 (hc h.symm)

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ Q] in
/-- An admissible `A` at `q` carries the Levi form of `ξ` to that of `ξ'` through the map of contact
lines it induces, which is `c q`. -/
private theorem distributionLeviForm_restrict_of_mem_legendrianDataSet
    (hA : A ∈ legendrianDataSet J ξ ξ' i g c q)
    (hAξ : ξ (i q) = (ξ' (g q)).comap A.toLinearMap) (u v : ξ (i q)) :
    distributionLeviForm ξ' (g q) (A.toLinearMap.restrict hAξ.le u)
        (A.toLinearMap.restrict hAξ.le v) =
      (ξ (i q)).mapQ (ξ' (g q)) A.toLinearMap hAξ.le (distributionLeviForm ξ (i q) u v) := by
  have hc : (ξ (i q)).mapQ (ξ' (g q)) A.toLinearMap hAξ.le = c q :=
    Submodule.linearMap_qext _ (LinearMap.ext fun w ↦ (hA.2.1 w))
  rw [hc]
  exact hA.2.2 u v _ _

/-! ### Gluing the first-order data -/

/-- **Admissible first-order data glue.** If admissible data, smooth in tangent coordinates, exist
over an open neighbourhood of every point of `Q`, then they exist globally: the local data are
glued by a smooth partition of unity, the admissible data at each point forming a convex set. -/
private theorem exists_forall_mem_legendrianDataSet [T2Space Q]
    [SigmaCompactSpace Q] (hi : IsHorizontalMap J ξ i) (hg : IsLegendrianImmersion J ξ' g)
    (hloc : ∀ q₀, ∃ U : Set Q, IsOpen U ∧ q₀ ∈ U ∧
      ∃ A : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (g q),
        (∀ q ∈ U, ContMDiffAt J 𝓘(ℝ, E →L[ℝ] F) ∞ (inTangentCoordinates I K i g A q) q) ∧
        ∀ q ∈ U, A q ∈ legendrianDataSet J ξ ξ' i g c q) :
    ∃ A : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (g q),
      (∀ q, ContMDiffAt J 𝓘(ℝ, E →L[ℝ] F) ∞ (inTangentCoordinates I K i g A q) q) ∧
      ∀ q, A q ∈ legendrianDataSet J ξ ξ' i g c q := by
  choose U hUo hqU A hAs hAm using hloc
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate J isClosed_univ U hUo
    fun q _ ↦ mem_iUnion.2 ⟨q, hqU q⟩
  refine ⟨fun q ↦ ∑ᶠ j, ρ j q • A j q, fun q₀ ↦ ?_, fun q ↦ ?_⟩
  · -- In tangent coordinates at `q₀`, the glued data are the glued coordinate expressions.
    have heq : inTangentCoordinates I K i g (fun q ↦ ∑ᶠ j, ρ j q • A j q) q₀ =
        fun q ↦ ∑ᶠ j, ρ j q • inTangentCoordinates I K i g (A j) q₀ q := by
      funext q
      let L : (TangentSpace I (i q) →L[ℝ] TangentSpace K (g q)) →ₗ[ℝ] E →L[ℝ] F :=
        { toFun := fun X ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I) F (TangentSpace K)
            (i q₀) (i q) (g q₀) (g q) X
          map_add' := fun X Y ↦ by
            simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.add_comp,
              ContinuousLinearMap.comp_add]
          map_smul' := fun r X ↦ by
            simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.smul_comp,
              ContinuousLinearMap.comp_smul, RingHom.id_apply] }
      have hfin : (support fun j ↦ ρ j q • A j q).Finite :=
        (ρ.locallyFinite.point_finite q).subset fun j hj ↦ support_smul_subset_left _ _ hj
      exact (map_finsum L hfin).trans (finsum_congr fun j ↦ map_smul L _ _)
    rw [heq]
    exact ρ.contMDiffAt_finsum fun j hj ↦ hAs j q₀ (hρ j hj)
  · exact (convex_legendrianDataSet hi hg q).finsum_mem (fun j ↦ ρ.nonneg j q)
      (ρ.sum_eq_one (mem_univ q)) fun j hj ↦ hAm j q (hρ j (subset_tsupport _ hj))

/-! ### Local contact germs give admissible data -/

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ Q] in
/-- The differential of a partial diffeomorphism `φ` carrying `ξ` onto `ξ'` carries the Levi form
of `ξ` at a point `x` of its source to that of `ξ'` at `φ x`, read at any point `y` equal to
`φ x`, through the map of contact lines it induces. -/
private theorem distributionLeviForm_restrict_mfderiv_of_eq
    (φ : PartialDiffeomorph I K M N ∞) (hξ : IsContMDiffDistribution I ∞ (finrank ℝ E - 1) ξ)
    (hξ' : IsContMDiffDistribution K ∞ (finrank ℝ F - 1) ξ')
    (hφ : ∀ x ∈ φ.source, (ξ x).map (mfderiv I K φ x).toLinearMap = ξ' (φ x)) {x : M}
    (hx : x ∈ φ.source) {y : N} (hy : φ x = y)
    (hle : ξ x ≤ (ξ' y).comap (mfderiv I K φ x).toLinearMap) (u v : ξ x) :
    distributionLeviForm ξ' y ((mfderiv I K φ x).toLinearMap.restrict hle u)
        ((mfderiv I K φ x).toLinearMap.restrict hle v) =
      (ξ x).mapQ (ξ' y) (mfderiv I K φ x).toLinearMap hle (distributionLeviForm ξ x u v) := by
  subst hy
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hcomap {z : M} (hz : z ∈ φ.source) :
      ξ z = (ξ' (φ z)).comap (mfderiv I K φ z).toLinearMap := by
    rw [← hφ z hz, Submodule.comap_map_eq_of_injective (φ.isInvertible_mfderiv hn hz).injective]
  refine distributionLeviForm_restrict_mfderiv (hξ.of_le (by simp)) (hξ'.of_le (by simp))
    ((φ.contMDiffOn _ hx).contMDiffAt (φ.open_source.mem_nhds hx)) (by simp)
    (φ.isInvertible_mfderiv hn hx) _ ?_ u v
  filter_upwards [φ.open_source.mem_nhds hx] with z hz w hw
  rw [hcomap hz, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
    (φ.isInvertible_mfderiv hn hz).self_apply_inverse]
  exact hw

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ E'] [IsManifold I ∞ M]
  [IsManifold K ∞ N] [IsManifold J ∞ Q] in
/-- If a partial diffeomorphism `φ` carrying `ξ` onto `ξ'` induces a linear map `c'` of contact
lines at a point `x` of its source, read at any point `y` equal to `φ x`, then `c'` is
injective. -/
private theorem injective_of_partialDiffeomorph (φ : PartialDiffeomorph I K M N ∞)
    (hφ : ∀ x ∈ φ.source, (ξ x).map (mfderiv I K φ x).toLinearMap = ξ' (φ x)) {x : M}
    (hx : x ∈ φ.source) {y : N} (hy : φ x = y)
    {c' : (TangentSpace I x ⧸ ξ x) →ₗ[ℝ] TangentSpace K y ⧸ ξ' y}
    (hc : ∀ v, (ξ' y).mkQ (mfderiv I K φ x v) = c' ((ξ x).mkQ v)) : Injective c' := by
  subst hy
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  induction a using Submodule.Quotient.induction_on with
  | H v =>
    rw [← Submodule.mkQ_apply, ← hc v, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      ← hφ _ hx] at ha
    obtain ⟨w, hw, hwv⟩ := ha
    rw [(φ.isInvertible_mfderiv hn hx).injective hwv] at hw
    exact (Submodule.Quotient.mk_eq_zero _).2 hw

omit [FiniteDimensional ℝ E'] in
/-- **Local contact germs give admissible data.** If a partial diffeomorphism `φ` carrying `ξ`
onto `ξ'` extends `g` over an open set `U` of `Q` and induces `c` on contact lines along `i(U)`,
then its differentials along `i(U)` are admissible data over `U`, smooth in tangent coordinates. -/
private theorem legendrianData_of_partialDiffeomorph
    (hξ : IsContMDiffDistribution I ∞ (finrank ℝ E - 1) ξ)
    (hξ' : IsContMDiffDistribution K ∞ (finrank ℝ F - 1) ξ') (hi : ContMDiff J I ∞ i)
    {U : Set Q} (hU : IsOpen U) (φ : PartialDiffeomorph I K M N ∞)
    (hφU : ∀ q ∈ U, i q ∈ φ.source ∧ φ (i q) = g q)
    (hφ : ∀ x ∈ φ.source, (ξ x).map (mfderiv I K φ x).toLinearMap = ξ' (φ x))
    (hc : ∀ q ∈ U, ∀ v, (ξ' (g q)).mkQ (mfderiv I K φ (i q) v) = c q ((ξ (i q)).mkQ v)) :
    (∀ q ∈ U, ContMDiffAt J 𝓘(ℝ, E →L[ℝ] F) ∞
        (inTangentCoordinates I K i g (fun q ↦ mfderiv I K φ (i q)) q) q) ∧
      ∀ q ∈ U, mfderiv I K φ (i q) ∈ legendrianDataSet J ξ ξ' i g c q := by
  have hφc {q : Q} (hq : q ∈ U) : ContMDiffAt I K ∞ φ (i q) :=
    (φ.contMDiffOn _ (hφU q hq).1).contMDiffAt (φ.open_source.mem_nhds (hφU q hq).1)
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ⟨?_, hc q hq, fun u v hu hv ↦ ?_⟩⟩
  · -- Near `q`, `g = φ ∘ i`, and the differential of `φ` along `i` is smooth.
    refine (ContMDiffAt.mfderiv (fun _ ↦ φ) i ((hφc hq).comp (q, i q) contMDiffAt_snd) (hi q)
      (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hq] with x hx
    simp only [inTangentCoordinates]
    rw [(hφU x hx).2, (hφU q hq).2]
  · have hgq : g =ᶠ[𝓝 q] ⇑φ ∘ i := by
      filter_upwards [hU.mem_nhds hq] with x hx
      exact (hφU x hx).2.symm
    rw [hgq.mfderiv_eq, mfderiv_comp q ((hφc hq).mdifferentiableAt (by simp))
      ((hi q).mdifferentiableAt (by simp))]
    -- The cast between the tangent spaces at the equal points `φ (i q)` and `g q` is the identity.
    ext v
    rfl
  · have hle : ξ (i q) ≤ (ξ' (g q)).comap (mfderiv I K φ (i q)).toLinearMap := fun w hw ↦ by
      have h0 : (ξ (i q)).mkQ w = 0 := (Submodule.Quotient.mk_eq_zero _).2 hw
      exact (Submodule.Quotient.mk_eq_zero (ξ' (g q)) (x := mfderiv I K φ (i q) w)).1
        ((hc q hq w).trans (by rw [h0, map_zero]; rfl))
    have hcq : (ξ (i q)).mapQ (ξ' (g q)) (mfderiv I K φ (i q)).toLinearMap hle = c q :=
      Submodule.linearMap_qext _ (LinearMap.ext fun w ↦ hc q hq w)
    rw [← hcq]
    exact distributionLeviForm_restrict_mfderiv_of_eq φ hξ hξ' hφ (hφU q hq).1 (hφU q hq).2 hle u v

/-! ### Gluing contact neighbourhood germs -/

namespace SmoothEmbedding

/-- **Contact neighbourhood germs glue along a Legendrian submanifold.** Let `ξ` and `ξ'` be smooth
contact structures on Hausdorff second-countable boundaryless manifolds `M` and `N`, let
`i : Q → M` be a smooth embedding of a nonempty boundaryless manifold which is a Legendrian
immersion for `ξ`, and let `g : Q → N` be a Legendrian immersion for `ξ'` inducing the topology of
`Q`. Fix linear maps `c q : T_{i q} M ⧸ ξ (i q) → T_{g q} N ⧸ ξ' (g q)` of contact lines. Suppose
that every point of `Q` has an open neighbourhood `U` with a partial diffeomorphism `φ_U` from `M`
to `N`, whose source contains `i(U)`, with `φ_U ∘ i = g` on `U`, whose differential carries `ξ`
onto `ξ'` at every point of its source and induces `c q` on contact lines at `i q` for `q ∈ U`.
Then there is one partial diffeomorphism `φ` from `M` to `N` whose source contains `i(Q)`, with
`φ ∘ i = g`, whose differential carries `ξ` onto `ξ'` at every point of its source. No contact
form, coorientation or compactness is needed. -/
theorem exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_of_isLegendrianImmersion
    [I.Boundaryless] [T2Space M] [SecondCountableTopology M] [J.Boundaryless]
    [K.Boundaryless] [T2Space N] [SecondCountableTopology N] [Nonempty Q]
    (i : SmoothEmbedding J I ∞ Q M) (hξ : IsContMDiffDistribution I ∞ (finrank ℝ E - 1) ξ)
    (hξ' : IsContMDiffDistribution K ∞ (finrank ℝ F - 1) ξ') (hi : IsLegendrianImmersion J ξ i)
    (hg : IsLegendrianImmersion J ξ' g) (hgi : Topology.IsInducing g)
    (c : ∀ q, (TangentSpace I (i q) ⧸ ξ (i q)) →ₗ[ℝ] TangentSpace K (g q) ⧸ ξ' (g q))
    (hloc : ∀ q₀, ∃ U : Set Q, IsOpen U ∧ q₀ ∈ U ∧ ∃ φ : PartialDiffeomorph I K M N ∞,
      (∀ q ∈ U, i q ∈ φ.source ∧ φ (i q) = g q) ∧
      (∀ x ∈ φ.source, (ξ x).map (mfderiv I K φ x).toLinearMap = ξ' (φ x)) ∧
      ∀ q ∈ U, ∀ v, (ξ' (g q)).mkQ (mfderiv I K φ (i q) v) = c q ((ξ (i q)).mkQ v)) :
    ∃ φ : PartialDiffeomorph I K M N ∞, range i ⊆ φ.source ∧ ⇑φ ∘ i = g ∧
      ∀ x ∈ φ.source, (ξ x).map (mfderiv I K φ x).toLinearMap = ξ' (φ x) := by
  have : T2Space Q := i.isEmbedding.t2Space
  have : SecondCountableTopology Q := i.isEmbedding.isInducing.secondCountableTopology
  have : LocallyCompactSpace Q := Manifold.locallyCompact_of_finiteDimensional J
  have hc (q : Q) : Injective (c q) := by
    obtain ⟨U, -, hqU, φ, hφU, hφ, hcφ⟩ := hloc q
    exact injective_of_partialDiffeomorph φ hφ (hφU q hqU).1 (hφU q hqU).2 (hcφ q hqU)
  -- Glue the differentials of the local germs into global admissible data.
  obtain ⟨A, hA, hAm⟩ := exists_forall_mem_legendrianDataSet hi.isHorizontalMap hg fun q₀ ↦ by
    obtain ⟨U, hU, hqU, φ, hφU, hφ, hcφ⟩ := hloc q₀
    exact ⟨U, hU, hqU, _, legendrianData_of_partialDiffeomorph hξ hξ' i.contMDiff hU φ hφU hφ hcφ⟩
  have hAξ (q : Q) := eq_comap_of_mem_legendrianDataSet (hc q) (hAm q)
  exact i.exists_partialDiffeomorph_comp_eq_map_mfderiv_eq hξ hξ'
    (fun q ↦ hi.isContactDistribution.bijective_distributionLeviForm (i q))
    hg.isImmersion.contMDiff hgi hA
    (fun q ↦ isInvertible_of_mem_legendrianDataSet hi hg (hc q) (hAm q)) (fun q ↦ (hAm q).1) hAξ
    fun q u v ↦ distributionLeviForm_restrict_of_mem_legendrianDataSet (hAm q) (hAξ q) u v

end SmoothEmbedding

end TauCeti
