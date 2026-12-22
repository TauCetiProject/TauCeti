/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.ConformalSymplecticNormal
public import TauCeti.Geometry.Contact.PrescribedDerivative.Distribution
import TauCeti.Geometry.Contact.Levi
import TauCeti.Geometry.Manifold.PartitionOfUnity.TangentCoordinates
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Gluing first-order data along an isotropic submanifold

Let `ξ` be a smooth contact structure and `ξ'` a smooth hyperplane field on manifolds `M` and `N` of
the same dimension, given by their hyperplanes alone, so that the contact lines `TM ⧸ ξ` and
`TN ⧸ ξ'` may be nontrivial. Let `i : Q → M` be a smooth embedding and `g : Q → N` a smooth map
inducing the topology of `Q` and isotropic for `ξ'`. Fix injective linear maps
`c q : T_{i q} M ⧸ ξ (i q) → T_{g q} N ⧸ ξ' (g q)` of contact lines and linear maps
`B q : T_{i q} M → T_{g q} N`. This file proves a local-to-global principle for contact
neighbourhood germs of `i(Q)`
(`exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_of_local_leviOrthogonal`, in the namespace
`TauCeti.SmoothEmbedding`): if every point of `Q` has an open neighbourhood `U` over which there
are admissible first-order data `A q : T_{i q} M → T_{g q} N`, smooth in tangent coordinates, which
agree with `B q` on the Levi orthogonal `L_q` of the tangent image `d i_q (T_q Q)`
(`TauCeti.leviOrthogonal`), then `g` extends to one partial diffeomorphism `φ` from a
neighbourhood of all of `i(Q)` whose differential carries `ξ` onto `ξ'` and which induces `c q`
on contact lines at each point `i q`. The data are
*admissible* when `A q ∘ d i_q = d g_q`, `A q` induces `c q` on contact lines, and `A q` carries
the Levi form of `ξ` to that of `ξ'` through `c q`. Such data force `i` to be isotropic, since
`A q` carries `d i_q (T_q Q)` onto `d g_q (T_q Q) ⊆ ξ' (g q)` and `c q` is injective. Neither `Q`
nor the neighbourhoods need be compact. Such data come from local contact forms over open sets
where the contact lines are trivial; they are built there, compatibly with a common `B`, in
`TauCeti.Geometry.Contact.Isotropic.Distribution`, which proves the isotropic neighbourhood theorem
(`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_of_isHorizontalMap`).

**Admissible data agreeing on the Levi orthogonal form a convex set.** By the neighbourhood
theorem with prescribed first-order data
(`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_map_mfderiv_eq`), it suffices to glue
the local data into global admissible data. Admissible data are invertible: a vector killed by
`A q` lies in `ξ (i q)`, as `c q` is injective, and is Levi-orthogonal to all of `ξ (i q)`, so it
vanishes. Let `A₀` and `A₁` be admissible at `q` and equal on `L_q`, and let `w ∈ ξ (i q)`. Then
`A₁ w - A₀ w = A₀ x` for some `x ∈ ξ (i q)`, and for `l ∈ L_q`, where `A₀ l = A₁ l`, the Levi
condition gives `c q (L_ξ (l, x)) = L_ξ' (A₁ l, A₁ w) - L_ξ' (A₀ l, A₀ w) = 0`. So `x` is
Levi-orthogonal to `L_q`, hence lies in the tangent image of `i`
(`TauCeti.IsContactDistribution.mem_range_mfderiv_of_forall_mem_leviOrthogonal`), and
`A₁ w - A₀ w` lies in the tangent image of `g`, on which the Levi form of `ξ'` vanishes because `g`
is isotropic. Expanding the Levi form of `ξ'` on `A₀ + t (A₁ - A₀)`, the quadratic term in `t`
therefore vanishes, and the linear term vanishes because it does at `t = 1`
(`TauCeti.distributionLeviForm_one_sub_smul_add_smul_apply`). Without the agreement
on `L_q` the quadratic term need not vanish when `i` is not Legendrian. The local data are glued by
a smooth partition of unity on `Q`
(`TauCeti.exists_forall_contMDiffAt_inTangentCoordinates_forall_mem_of_local`). For a Legendrian
`i` the Levi orthogonal is the tangent image itself, on which all admissible data equal `d g_q`;
this is the gluing of `TauCeti.Geometry.Contact.Legendrian.Glue`.

The neighbourhood theorem with prescribed first-order data makes the differential of `φ` at each
point `i q` agree with the glued data modulo `ξ'`, so `φ` induces `c` on contact lines along
`i(Q)`. When `i(Q)` is closed and isotropic for `ξ`, its version with prescribed differential on the
contact hyperplanes
(`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_mfderiv_apply_eq`)
makes the differential of `φ` equal to the glued data on `ξ (i q)`, hence to `B q` on the Levi
orthogonal
(`exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_mfderiv_apply_eq_of_local_leviOrthogonal`, in
the namespace `TauCeti.SmoothEmbedding`).

## Main results

* `exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_of_local_leviOrthogonal`, in the namespace
  `TauCeti.SmoothEmbedding`: first-order data along an isotropic embedding which induce the same
  map of contact lines and agree on the Levi orthogonal of the tangent image glue to a global
  contact neighbourhood germ inducing that map of contact lines.
* `exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_mfderiv_apply_eq_of_local_leviOrthogonal`, in
  the namespace `TauCeti.SmoothEmbedding`: for a closed isotropic embedding, the germ has the
  common values `B q` of the local data as differential on the Levi orthogonal.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 2.5 (the isotropic neighbourhood theorem).
-/

public section

noncomputable section

open Set Function Module Filter
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E F E' H G H' M N Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {K : ModelWithCorners ℝ F G} {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  [TopologicalSpace Q] [ChartedSpace H' Q]
  [IsManifold I ∞ M] [IsManifold K ∞ N] [IsManifold J ∞ Q]
  {ξ : Π x : M, Submodule ℝ (TangentSpace I x)} {ξ' : Π y : N, Submodule ℝ (TangentSpace K y)}
  {i : Q → M} {g : Q → N}

variable (J ξ ξ' i g) in
/-- The admissible first-order data at `q` along `i` and `g` for the map of contact lines `c q`,
with prescribed values `B q` on the Levi orthogonal of the tangent image of `i`: the linear maps
`A : T_{i q} M → T_{g q} N` with `A ∘ d i_q = d g_q`, inducing `c q` on contact lines, carrying the
Levi form of `ξ` to that of `ξ'` through `c q`, and equal to `B q` on the Levi orthogonal. -/
private def isotropicDataSet
    (c : ∀ q, (TangentSpace I (i q) ⧸ ξ (i q)) →ₗ[ℝ] TangentSpace K (g q) ⧸ ξ' (g q))
    (B : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (g q)) (q : Q) :
    Set (TangentSpace I (i q) →L[ℝ] TangentSpace K (g q)) :=
  {A | A.comp (mfderiv J I i q) = mfderiv J K g q ∧
    (∀ v, (ξ' (g q)).mkQ (A v) = c q ((ξ (i q)).mkQ v)) ∧
    (∀ (u v : ξ (i q)) (hu : A u ∈ ξ' (g q)) (hv : A v ∈ ξ' (g q)),
      distributionLeviForm ξ' (g q) ⟨A u, hu⟩ ⟨A v, hv⟩ = c q (distributionLeviForm ξ (i q) u v)) ∧
    ∀ v ∈ leviOrthogonal J ξ i q, A v = B q v}

variable {c : ∀ q, (TangentSpace I (i q) ⧸ ξ (i q)) →ₗ[ℝ] TangentSpace K (g q) ⧸ ξ' (g q)}
  {B : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (g q)}
  {q : Q} {A : TangentSpace I (i q) →L[ℝ] TangentSpace K (g q)}

omit [IsManifold J ∞ Q] in
/-- An admissible `A` at `q` satisfies `A ∘ d i_q = d g_q`. -/
private theorem comp_mfderiv_of_mem_isotropicDataSet (hA : A ∈ isotropicDataSet J ξ ξ' i g c B q) :
    A.comp (mfderiv J I i q) = mfderiv J K g q :=
  hA.1

omit [IsManifold J ∞ Q] in
/-- An admissible `A` at `q` induces `c q` on contact lines. -/
private theorem mkQ_apply_of_mem_isotropicDataSet (hA : A ∈ isotropicDataSet J ξ ξ' i g c B q)
    (v : TangentSpace I (i q)) : (ξ' (g q)).mkQ (A v) = c q ((ξ (i q)).mkQ v) :=
  hA.2.1 v

omit [IsManifold J ∞ Q] in
/-- An admissible `A` at `q` carries the Levi form of `ξ` to that of `ξ'` through `c q`. -/
private theorem distributionLeviForm_mk_of_mem_isotropicDataSet
    (hA : A ∈ isotropicDataSet J ξ ξ' i g c B q) (u v : ξ (i q)) (hu : A u ∈ ξ' (g q))
    (hv : A v ∈ ξ' (g q)) :
    distributionLeviForm ξ' (g q) ⟨A u, hu⟩ ⟨A v, hv⟩ = c q (distributionLeviForm ξ (i q) u v) :=
  hA.2.2.1 u v hu hv

omit [IsManifold J ∞ Q] in
/-- An admissible `A` at `q` equals `B q` on the Levi orthogonal of the tangent image of `i`. -/
private theorem apply_eq_of_mem_isotropicDataSet (hA : A ∈ isotropicDataSet J ξ ξ' i g c B q)
    {v : TangentSpace I (i q)} (hv : v ∈ leviOrthogonal J ξ i q) : A v = B q v :=
  hA.2.2.2 v hv

omit [IsManifold J ∞ Q] in
/-- An admissible `A` at `q` maps the contact hyperplane `ξ (i q)` into `ξ' (g q)`. -/
private theorem apply_mem_of_mem_isotropicDataSet (hA : A ∈ isotropicDataSet J ξ ξ' i g c B q)
    {w : TangentSpace I (i q)} (hw : w ∈ ξ (i q)) : A w ∈ ξ' (g q) :=
  Submodule.le_comap_of_mkQ_apply_eq (mkQ_apply_of_mem_isotropicDataSet hA) hw

omit [IsManifold J ∞ Q] in
/-- If `c q` is injective, an admissible `A` at `q` has `ξ (i q)` as the preimage of
`ξ' (g q)`. -/
private theorem eq_comap_of_mem_isotropicDataSet (hc : Injective (c q))
    (hA : A ∈ isotropicDataSet J ξ ξ' i g c B q) :
    ξ (i q) = (ξ' (g q)).comap A.toLinearMap :=
  Submodule.eq_comap_of_mkQ_apply_eq_of_injective (mkQ_apply_of_mem_isotropicDataSet hA) hc

omit [IsManifold J ∞ Q] in
/-- **Admissible data are invertible.** For a contact structure `ξ` and an injective `c q`, every
admissible `A` at `q` is a linear isomorphism, when `M` and `N` have the same dimension: a vector
killed by `A` lies in the contact hyperplane and is Levi-orthogonal to all of it. -/
private theorem isInvertible_of_mem_isotropicDataSet (hξ : IsContactDistribution I ∞ ξ)
    (hdim : finrank ℝ E = finrank ℝ F) (hc : Injective (c q))
    (hA : A ∈ isotropicDataSet J ξ ξ' i g c B q) : A.IsInvertible := by
  refine (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq hdim).2
    ((injective_iff_map_eq_zero A).2 fun v hv ↦ ?_)
  have hvξ : v ∈ ξ (i q) := by
    rw [eq_comap_of_mem_isotropicDataSet hc hA, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
      hv]
    exact zero_mem _
  have hAv : A v ∈ ξ' (g q) := by rw [hv]; exact zero_mem _
  have hv0 : (⟨A v, hAv⟩ : ξ' (g q)) = 0 := Subtype.ext hv
  -- `v` is Levi-orthogonal to the whole contact hyperplane, so it vanishes.
  have hL : distributionLeviForm ξ (i q) ⟨v, hvξ⟩ = 0 := LinearMap.ext fun w ↦ hc <| by
    rw [LinearMap.zero_apply, map_zero,
      ← distributionLeviForm_mk_of_mem_isotropicDataSet hA ⟨v, hvξ⟩ w hAv
        (apply_mem_of_mem_isotropicDataSet hA w.property),
      hv0, map_zero, LinearMap.zero_apply]
  have h0 := (hξ.bijective_distributionLeviForm (i q)).injective (hL.trans (map_zero _).symm)
  exact congrArg Subtype.val h0

/-- **The difference of two admissible data agreeing on the Levi orthogonal is tangential.** If
`A₀` and `A₁` are admissible at `q`, then `A₁ - A₀` maps the contact hyperplane `ξ (i q)` into the
tangent image `d g_q (T_q Q)`. -/
private theorem sub_apply_mem_range_mfderiv (hξ : IsContactDistribution I ∞ ξ)
    (hdim : finrank ℝ E = finrank ℝ F) (hc : Injective (c q))
    {A₀ A₁ : TangentSpace I (i q) →L[ℝ] TangentSpace K (g q)}
    (hA₀ : A₀ ∈ isotropicDataSet J ξ ξ' i g c B q) (hA₁ : A₁ ∈ isotropicDataSet J ξ ξ' i g c B q)
    (w : ξ (i q)) :
    A₁ w - A₀ w ∈ LinearMap.range (mfderiv J K g q).toLinearMap := by
  have : IsManifold J 2 Q := .of_le (n := ∞) (by simp)
  have : IsManifold I 2 M := .of_le (n := ∞) (by simp)
  have h₀ : A₀ w ∈ ξ' (g q) := apply_mem_of_mem_isotropicDataSet hA₀ w.property
  have h₁ : A₁ w ∈ ξ' (g q) := apply_mem_of_mem_isotropicDataSet hA₁ w.property
  -- Write `A₁ w - A₀ w = A₀ x`, with `x` in the contact hyperplane.
  obtain ⟨e, he⟩ := isInvertible_of_mem_isotropicDataSet hξ hdim hc hA₀
  set x := e.symm (A₁ w - A₀ w)
  have hAx : A₀ x = A₁ w - A₀ w := by
    have h := e.apply_symm_apply (A₁ w - A₀ w)
    rwa [← ContinuousLinearEquiv.coe_coe, he] at h
  have hxξ : x ∈ ξ (i q) := by
    rw [eq_comap_of_mem_isotropicDataSet hc hA₀, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
      hAx]
    exact sub_mem h₁ h₀
  have hAxξ : A₀ x ∈ ξ' (g q) := apply_mem_of_mem_isotropicDataSet hA₀ hxξ
  -- `x` is Levi-orthogonal to the Levi orthogonal, so it lies in the tangent image of `i`.
  obtain ⟨t, ht⟩ := hξ.mem_range_mfderiv_of_forall_mem_leviOrthogonal (a := ⟨x, hxξ⟩)
    fun l hl ↦ hc <| by
      have hl₀ := apply_mem_of_mem_isotropicDataSet hA₀ l.property
      have hl₁ := apply_mem_of_mem_isotropicDataSet hA₁ l.property
      have hBl : (⟨A₁ l, hl₁⟩ : ξ' (g q)) = ⟨A₀ l, hl₀⟩ :=
        Subtype.ext ((apply_eq_of_mem_isotropicDataSet hA₁ hl).trans
          (apply_eq_of_mem_isotropicDataSet hA₀ hl).symm)
      have hsub : (⟨A₀ x, hAxξ⟩ : ξ' (g q)) = ⟨A₁ w, h₁⟩ - ⟨A₀ w, h₀⟩ :=
        Subtype.ext hAx
      rw [map_zero, ← distributionLeviForm_mk_of_mem_isotropicDataSet hA₀ l ⟨x, hxξ⟩ hl₀ hAxξ,
        hsub, map_sub, distributionLeviForm_mk_of_mem_isotropicDataSet hA₀ l w hl₀ h₀, ← hBl,
        distributionLeviForm_mk_of_mem_isotropicDataSet hA₁ l w hl₁ h₁, sub_self]
  rw [ContinuousLinearMap.coe_coe, Submodule.coe_mk] at ht
  refine ⟨t, ?_⟩
  rw [ContinuousLinearMap.coe_coe, ← comp_mfderiv_of_mem_isotropicDataSet hA₀,
    ContinuousLinearMap.comp_apply, ht, hAx]

/-- **Admissible data agreeing on the Levi orthogonal form a convex set.** Along an isotropic map
`i` into a contact manifold and an isotropic map `g` of class `C²`, the conditions on first-order
data are affine once their values on the Levi orthogonal are fixed: the quadratic term of the Levi
condition vanishes, because the difference of two admissible data takes values in the isotropic
tangent image of `g`. -/
private theorem convex_isotropicDataSet (hξ : IsContactDistribution I ∞ ξ)
    (hξ' : IsContMDiffDistribution K ∞ (finrank ℝ F - 1) ξ')
    (hF : finrank ℝ F - 1 + 1 = finrank ℝ F)
    (hdim : finrank ℝ E = finrank ℝ F) (hgh : IsHorizontalMap J ξ' g) (hg : ContMDiff J K 2 g)
    (hc : ∀ q, Injective (c q)) (q : Q) : Convex ℝ (isotropicDataSet J ξ ξ' i g c B q) := by
  have : IsManifold J 2 Q := .of_le (n := ∞) (by simp)
  have : IsManifold K (1 + 1) N := .of_le (n := ∞) (by simp)
  intro A₀ hA₀ A₁ hA₁ a b _ _ hab
  obtain rfl : a = 1 - b := by linarith
  refine ⟨?_, fun v ↦ ?_, fun u v hu hv ↦ ?_, fun v hv ↦ ?_⟩
  · simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
      comp_mfderiv_of_mem_isotropicDataSet hA₀, comp_mfderiv_of_mem_isotropicDataSet hA₁]
    module
  · simp only [add_apply, smul_apply, map_add, map_smul, mkQ_apply_of_mem_isotropicDataSet hA₀,
      mkQ_apply_of_mem_isotropicDataSet hA₁]
    module
  swap
  · simp only [add_apply, smul_apply, apply_eq_of_mem_isotropicDataSet hA₀ hv,
      apply_eq_of_mem_isotropicDataSet hA₁ hv]
    module
  -- `A₁ - A₀` takes values in the tangent image of `g`, on which the Levi form of `ξ'` vanishes.
  refine distributionLeviForm_one_sub_smul_add_smul_apply (A₀ := A₀.toLinearMap)
    (A₁ := A₁.toLinearMap) (fun w ↦ apply_mem_of_mem_isotropicDataSet hA₀ w.property)
    (fun w ↦ apply_mem_of_mem_isotropicDataSet hA₁ w.property)
    (distributionLeviForm_mk_of_mem_isotropicDataSet hA₀)
    (distributionLeviForm_mk_of_mem_isotropicDataSet hA₁)
    (fun w w' _ _ ↦ ?_) b u v hu hv
  obtain ⟨k, hk⟩ := sub_apply_mem_range_mfderiv hξ hdim (hc q) hA₀ hA₁ w
  obtain ⟨k', hk'⟩ := sub_apply_mem_range_mfderiv hξ hdim (hc q) hA₀ hA₁ w'
  rw [ContinuousLinearMap.coe_coe] at hk hk'
  simpa only [ContinuousLinearMap.coe_coe, hk, hk'] using
    hgh.distributionLeviForm_eq_zero (hξ'.of_le (by simp)) hF le_rfl (hg q) k k'

omit [IsManifold J ∞ Q] in
/-- An admissible `A` at `q` carries the Levi form of `ξ` to that of `ξ'` through the map of contact
lines it induces, which is `c q`. -/
private theorem distributionLeviForm_restrict_of_mem_isotropicDataSet
    (hA : A ∈ isotropicDataSet J ξ ξ' i g c B q)
    (hAξ : ξ (i q) = (ξ' (g q)).comap A.toLinearMap) (u v : ξ (i q)) :
    distributionLeviForm ξ' (g q) (A.toLinearMap.restrict hAξ.le u)
        (A.toLinearMap.restrict hAξ.le v) =
      (ξ (i q)).mapQ (ξ' (g q)) A.toLinearMap hAξ.le (distributionLeviForm ξ (i q) u v) := by
  rw [Submodule.mapQ_eq_of_mkQ_apply_eq (mkQ_apply_of_mem_isotropicDataSet hA)]
  exact distributionLeviForm_mk_of_mem_isotropicDataSet hA u v _ _

/-! ### Gluing contact neighbourhood germs -/

namespace SmoothEmbedding

/-- **Gluing local first-order data.** Local admissible data along `i`, agreeing on the Levi
orthogonal with one global field `B`, glue to global admissible data, smooth in tangent
coordinates. -/
private theorem exists_forall_mem_isotropicDataSet
    [FiniteDimensional ℝ E'] [T2Space M] [SecondCountableTopology M] [Nonempty Q]
    (i : SmoothEmbedding J I ∞ Q M) (hξ : IsContactDistribution I ∞ ξ)
    (hξ' : IsContMDiffDistribution K ∞ (finrank ℝ F - 1) ξ') (hg : ContMDiff J K ∞ g)
    (hgh : IsHorizontalMap J ξ' g) (hdim : finrank ℝ E = finrank ℝ F)
    (c : ∀ q, (TangentSpace I (i q) ⧸ ξ (i q)) →ₗ[ℝ] TangentSpace K (g q) ⧸ ξ' (g q))
    (hc : ∀ q, Injective (c q)) (B : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (g q))
    (hloc : ∀ q₀, ∃ U : Set Q, IsOpen U ∧ q₀ ∈ U ∧
      ∃ A : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (g q),
        (∀ q ∈ U, ContMDiffAt J 𝓘(ℝ, E →L[ℝ] F) ∞ (inTangentCoordinates I K i g A q) q) ∧
        ∀ q ∈ U, (A q).comp (mfderiv J I i q) = mfderiv J K g q ∧
          (∀ v, (ξ' (g q)).mkQ (A q v) = c q ((ξ (i q)).mkQ v)) ∧
          (∀ (u v : ξ (i q)) (hu : A q u ∈ ξ' (g q)) (hv : A q v ∈ ξ' (g q)),
            distributionLeviForm ξ' (g q) ⟨A q u, hu⟩ ⟨A q v, hv⟩ =
              c q (distributionLeviForm ξ (i q) u v)) ∧
          ∀ v ∈ leviOrthogonal J ξ i q, A q v = B q v) :
    ∃ A : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (g q),
      (∀ q, ContMDiffAt J 𝓘(ℝ, E →L[ℝ] F) ∞ (inTangentCoordinates I K i g A q) q) ∧
        ∀ q, A q ∈ isotropicDataSet J ξ ξ' i g c B q := by
  have : T2Space Q := i.isEmbedding.t2Space
  have : SecondCountableTopology Q := i.isEmbedding.isInducing.secondCountableTopology
  have : LocallyCompactSpace Q := Manifold.locallyCompact_of_finiteDimensional J
  have : Nonempty M := ⟨i (Classical.arbitrary Q)⟩
  -- The dimension of `N` is that of the odd-dimensional contact manifold `M`, so it is positive.
  have hF : finrank ℝ F - 1 + 1 = finrank ℝ F := by
    have := hξ.finrank_sub_one_add_one
    omega
  exact exists_forall_contMDiffAt_inTangentCoordinates_forall_mem_of_local
    (S := isotropicDataSet J ξ ξ' i g c B)
    (convex_isotropicDataSet hξ hξ' hF hdim hgh (hg.of_le (by simp)) hc) hloc

/-- **Contact neighbourhood germs of an isotropic submanifold from local first-order data.** Let
`ξ` be a smooth contact structure and `ξ'` a smooth hyperplane field on Hausdorff second-countable
boundaryless manifolds `M` and `N` of the same dimension, let `i : Q → M` be a smooth embedding of
a nonempty boundaryless manifold, and let `g : Q → N` be a smooth map horizontal (isotropic) for
`ξ'` inducing the topology of `Q`. Fix injective linear maps
`c q : T_{i q} M ⧸ ξ (i q) → T_{g q} N ⧸ ξ' (g q)` of contact lines and linear maps
`B q : T_{i q} M → T_{g q} N`. Suppose that every point of `Q` has an open neighbourhood `U` with
linear maps `A q : T_{i q} M → T_{g q} N`, smooth in tangent coordinates at the points of `U`, such
that for `q ∈ U`: `A q ∘ d i_q = d g_q`, `A q` induces `c q` on contact lines, `A q` carries the
Levi form of `ξ` to that of `ξ'` through `c q`, and `A q` equals `B q` on the Levi orthogonal of
the tangent image of `i`. Then there is a partial diffeomorphism `φ` from `M` to `N` whose source
contains `i(Q)`, with `φ ∘ i = g`, whose differential carries `ξ` onto `ξ'` at every point of its
source, and which induces `c` on contact lines along `i(Q)`: `dφ_(i q) v = c q [v]` modulo
`ξ' (g q)`. No contact form, coorientation or compactness is needed. The local data force `i` to be
isotropic for `ξ`, as `c q` is injective. -/
theorem exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_of_local_leviOrthogonal
    [FiniteDimensional ℝ E'] [I.Boundaryless] [T2Space M] [SecondCountableTopology M]
    [J.Boundaryless] [K.Boundaryless] [T2Space N] [SecondCountableTopology N] [Nonempty Q]
    (i : SmoothEmbedding J I ∞ Q M) (hξ : IsContactDistribution I ∞ ξ)
    (hξ' : IsContMDiffDistribution K ∞ (finrank ℝ F - 1) ξ') (hg : ContMDiff J K ∞ g)
    (hgh : IsHorizontalMap J ξ' g) (hgi : Topology.IsInducing g) (hdim : finrank ℝ E = finrank ℝ F)
    (c : ∀ q, (TangentSpace I (i q) ⧸ ξ (i q)) →ₗ[ℝ] TangentSpace K (g q) ⧸ ξ' (g q))
    (hc : ∀ q, Injective (c q)) (B : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (g q))
    (hloc : ∀ q₀, ∃ U : Set Q, IsOpen U ∧ q₀ ∈ U ∧
      ∃ A : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (g q),
        (∀ q ∈ U, ContMDiffAt J 𝓘(ℝ, E →L[ℝ] F) ∞ (inTangentCoordinates I K i g A q) q) ∧
        ∀ q ∈ U, (A q).comp (mfderiv J I i q) = mfderiv J K g q ∧
          (∀ v, (ξ' (g q)).mkQ (A q v) = c q ((ξ (i q)).mkQ v)) ∧
          (∀ (u v : ξ (i q)) (hu : A q u ∈ ξ' (g q)) (hv : A q v ∈ ξ' (g q)),
            distributionLeviForm ξ' (g q) ⟨A q u, hu⟩ ⟨A q v, hv⟩ =
              c q (distributionLeviForm ξ (i q) u v)) ∧
          ∀ v ∈ leviOrthogonal J ξ i q, A q v = B q v) :
    ∃ φ : PartialDiffeomorph I K M N ∞, range i ⊆ φ.source ∧ ⇑φ ∘ i = g ∧
      (∀ x ∈ φ.source, (ξ x).map (mfderiv I K φ x).toLinearMap = ξ' (φ x)) ∧
      ∀ q v, (ξ' (g q)).mkQ (mfderiv I K φ (i q) v) = c q ((ξ (i q)).mkQ v) := by
  -- Glue the local data into global admissible data.
  obtain ⟨A, hA, hAm⟩ := exists_forall_mem_isotropicDataSet i hξ hξ' hg hgh hdim c hc B hloc
  have hAξ (q : Q) := eq_comap_of_mem_isotropicDataSet (hc q) (hAm q)
  exact (i.exists_partialDiffeomorph_comp_eq_map_mfderiv_eq hξ.isContMDiffDistribution hξ'
    (fun q ↦ hξ.bijective_distributionLeviForm (i q)) hg hgi hA
    (fun q ↦ isInvertible_of_mem_isotropicDataSet hξ hdim (hc q) (hAm q))
    (fun q ↦ comp_mfderiv_of_mem_isotropicDataSet (hAm q)) hAξ
    fun q u v ↦ distributionLeviForm_restrict_of_mem_isotropicDataSet (hAm q) (hAξ q) u v).imp
    fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1, fun q v ↦
      (h.2.2.2 q v).trans (mkQ_apply_of_mem_isotropicDataSet (hAm q) v)⟩

/-- **Contact neighbourhood germs of a closed isotropic submanifold realizing glued first-order
data on the Levi orthogonal.** In the setting of
`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_of_local_leviOrthogonal`,
suppose moreover that `i(Q)` is closed in `M`. Then `φ` can be chosen so that its differential at
every point `i q` equals `B q` on the Levi orthogonal of the tangent image of `i`. In particular it
induces on the conformal symplectic normal spaces of `i(Q)` the map given by `B`. Isotropy of `i`
is not assumed: the local data force it. -/
theorem exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_mfderiv_apply_eq_of_local_leviOrthogonal
    [FiniteDimensional ℝ E'] [I.Boundaryless] [T2Space M] [SecondCountableTopology M]
    [J.Boundaryless] [K.Boundaryless] [T2Space N] [SecondCountableTopology N] [Nonempty Q]
    (i : SmoothEmbedding J I ∞ Q M) (hic : IsClosed (range i)) (hξ : IsContactDistribution I ∞ ξ)
    (hξ' : IsContMDiffDistribution K ∞ (finrank ℝ F - 1) ξ') (hg : ContMDiff J K ∞ g)
    (hgh : IsHorizontalMap J ξ' g) (hgi : Topology.IsInducing g) (hdim : finrank ℝ E = finrank ℝ F)
    (c : ∀ q, (TangentSpace I (i q) ⧸ ξ (i q)) →ₗ[ℝ] TangentSpace K (g q) ⧸ ξ' (g q))
    (hc : ∀ q, Injective (c q)) (B : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (g q))
    (hloc : ∀ q₀, ∃ U : Set Q, IsOpen U ∧ q₀ ∈ U ∧
      ∃ A : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (g q),
        (∀ q ∈ U, ContMDiffAt J 𝓘(ℝ, E →L[ℝ] F) ∞ (inTangentCoordinates I K i g A q) q) ∧
        ∀ q ∈ U, (A q).comp (mfderiv J I i q) = mfderiv J K g q ∧
          (∀ v, (ξ' (g q)).mkQ (A q v) = c q ((ξ (i q)).mkQ v)) ∧
          (∀ (u v : ξ (i q)) (hu : A q u ∈ ξ' (g q)) (hv : A q v ∈ ξ' (g q)),
            distributionLeviForm ξ' (g q) ⟨A q u, hu⟩ ⟨A q v, hv⟩ =
              c q (distributionLeviForm ξ (i q) u v)) ∧
          ∀ v ∈ leviOrthogonal J ξ i q, A q v = B q v) :
    ∃ φ : PartialDiffeomorph I K M N ∞, range i ⊆ φ.source ∧ ⇑φ ∘ i = g ∧
      (∀ x ∈ φ.source, (ξ x).map (mfderiv I K φ x).toLinearMap = ξ' (φ x)) ∧
      (∀ q v, (ξ' (g q)).mkQ (mfderiv I K φ (i q) v) = c q ((ξ (i q)).mkQ v)) ∧
      ∀ q, ∀ v ∈ leviOrthogonal J ξ i q, mfderiv I K φ (i q) v = B q v := by
  obtain ⟨A, hA, hAm⟩ := exists_forall_mem_isotropicDataSet i hξ hξ' hg hgh hdim c hc B hloc
  have hAξ (q : Q) := eq_comap_of_mem_isotropicDataSet (hc q) (hAm q)
  -- The data force `i` to be isotropic: `A q` carries `d i_q t` to `d g_q t ∈ ξ' (g q)`.
  have hi : IsHorizontalMap J ξ i := isHorizontalMap_iff.2 fun q t ↦ by
    rw [hAξ q, Submodule.mem_comap, ContinuousLinearMap.coe_coe, ← ContinuousLinearMap.comp_apply,
      comp_mfderiv_of_mem_isotropicDataSet (hAm q)]
    exact hgh.mfderiv_mem q t
  -- On the contact hyperplanes along `i(Q)` the germ has the differential `A`, which is `B` on the
  -- Levi orthogonal.
  obtain ⟨φ, hsrc, hφi, hφ, hφL, hφd⟩ :=
    i.exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_mfderiv_apply_eq hic hi
      hξ.isContMDiffDistribution hξ' (fun q ↦ hξ.bijective_distributionLeviForm (i q)) hg hgi hA
      (fun q ↦ isInvertible_of_mem_isotropicDataSet hξ hdim (hc q) (hAm q))
      (fun q ↦ comp_mfderiv_of_mem_isotropicDataSet (hAm q)) hAξ
      fun q u v ↦ distributionLeviForm_restrict_of_mem_isotropicDataSet (hAm q) (hAξ q) u v
  exact ⟨φ, hsrc, hφi, hφ, fun q v ↦ (hφL q v).trans (mkQ_apply_of_mem_isotropicDataSet (hAm q) v),
    fun q v hv ↦
      (hφd q v (leviOrthogonal_le hv)).trans (apply_eq_of_mem_isotropicDataSet (hAm q) hv)⟩

end SmoothEmbedding

end TauCeti
