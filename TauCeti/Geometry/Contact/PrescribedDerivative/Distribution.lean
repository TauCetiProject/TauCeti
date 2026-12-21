/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Interpolation.Distribution
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.Distribution.Diffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
import TauCeti.Geometry.Manifold.TubularNeighborhood.PrescribedDifferential

/-!
# Contact structures: neighbourhood germs with prescribed first-order data

Let `ξ` and `ξ'` be smooth hyperplane fields on manifolds `M` and `N`, given by their hyperplanes
alone. This file shows that a partial diffeomorphism between neighbourhoods of two submanifolds
whose differential carries `ξ` onto `ξ'` can be built from its first-order data along them. No
contact form, coorientation, isotropy or compactness is assumed: the contact lines `TM ⧸ ξ` and
`TN ⧸ ξ'` may be nontrivial line bundles. This is the version for contact structures of the
construction for contact forms in `TauCeti.Geometry.Contact.PrescribedDerivative`, which needs
global defining forms and yields a positive conformal factor.

**Correcting a partial diffeomorphism.** Let `Ψ` be a partial diffeomorphism from `M` to `N`, and
let `S` be a set of points of its source at which the Levi form of `ξ` is nondegenerate. Suppose
that at every `x ∈ S` the differential of `Ψ` carries the first-order data of `ξ` to those of
`ξ'`: `ξ x = (dΨ_x)⁻¹ (ξ' (Ψ x))`, and

`L_ξ' (dΨ u, dΨ v) = dΨ (L_ξ (u, v)) mod ξ' (Ψ x)` for `u, v ∈ ξ x`,

where `L` is the Levi form (`TauCeti.distributionLeviForm`), with values in the contact line. Then
`Ψ` can be corrected to a partial diffeomorphism `φ` which agrees with `Ψ` on `S` and whose
differential carries `ξ` onto `ξ'` at every point of its source
(`PartialDiffeomorph.exists_eqOn_map_mfderiv_eq`). On the source of `Ψ`, the restriction of `ξ`
and the pullback of `ξ'` along `Ψ` agree to first order along `S`, so relative Gray stability for
hyperplane fields agreeing to first order
(`IsContMDiffDistribution.exists_partialDiffeomorph_map_mfderiv_eq_of_distributionLeviForm_eq`, in
the namespace `TauCeti`) gives a partial diffeomorphism `Θ` of that source fixing `S` and carrying
the first onto the second, and `φ = Ψ ∘ Θ`. The Levi forms are compared through their naturality
under local diffeomorphisms (`TauCeti.distributionLeviForm_mfderivRestrictEquiv`). Along `S` the
differential of `Θ` induces the identity on the contact lines, so `φ` induces the same map of
contact lines as `Ψ` there.

**Prescribed first-order data along an embedding.** Let `i : Q → M` be a smooth embedding and
`g : Q → N` a smooth map inducing the topology of `Q`, and let `A q : T_{i q} M → T_{g q} N` be
linear isomorphisms, smooth in tangent coordinates, extending the differential of `g` along `i`,
`A q ∘ d i_q = d g_q`. If the Levi form of `ξ` is nondegenerate along `i(Q)`,
`ξ (i q) = (A q)⁻¹ (ξ' (g q))` and `A q` carries the Levi form of `ξ` to that of `ξ'` through the
map of contact lines it induces, then there is a partial diffeomorphism `φ` from a neighbourhood of
`i(Q)` with `φ ∘ i = g` whose differential carries `ξ` onto `ξ'` at every point of its source
(`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_map_mfderiv_eq`). The data `A` are
first realized as the differential of a partial diffeomorphism `Ψ` with `Ψ ∘ i = g`
(`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_mfderiv_eq`), which is then corrected as above.
These conditions are also necessary, with `A q = dφ_{i q}`, since the differential of a
contactomorphism preserves Levi forms (`PartialDiffeomorph.distributionLeviForm_restrict_mfderiv`,
from the naturality `TauCeti.distributionLeviForm_restrict_mfderiv`); so they
characterize the maps `g` that extend to such a `φ`
(`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_iff`). The map `φ` is
not claimed to have differential `A` along `i(Q)`, but it induces the same map of contact lines
`T_{i q} M ⧸ ξ (i q) → T_{g q} N ⧸ ξ' (g q)` as `A q`.

**Prescribed differential on the contact hyperplanes.** When `i(Q)` is closed in `M` and isotropic
for `ξ`, the correction can be taken with identity differential on the contact hyperplanes along
`i(Q)`
(`IsContMDiffDistribution.exists_partialDiffeomorph_map_mfderiv_eq_mfderiv_apply_eq_self_of_distributionLeviForm_eq`,
in the namespace `TauCeti`). Then `φ` has differential `A q` on the contact hyperplane `ξ (i q)`
at every point `i q`
(`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_mfderiv_apply_eq`).

## Main results

* `PartialDiffeomorph.exists_eqOn_map_mfderiv_eq`: a partial diffeomorphism whose differential
  carries the first-order data of `ξ` to those of `ξ'` along `S` agrees on `S` with a partial
  diffeomorphism from a neighbourhood of `S` carrying `ξ` onto `ξ'` and inducing the same map of
  contact lines along `S`.
* `TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_map_mfderiv_eq`: an identification of
  the first-order data of two hyperplane fields along an embedded submanifold, over a map `g`,
  extends `g` to a partial diffeomorphism from a neighbourhood of the submanifold carrying one onto
  the other and inducing the prescribed map of contact lines.
* `TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_mfderiv_apply_eq`:
  along a closed isotropic submanifold, the extension can be chosen with differential `A` on the
  contact hyperplanes.
* `TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_iff`: the maps `g`
  admitting such an extension are characterized by these first-order data.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Theorem 2.2.2 (Gray stability) and Section 2.5 (neighbourhood theorems, which compare two
  contact structures after identifying their first-order data along the submanifold).
-/

public section

noncomputable section

open Set Function TopologicalSpace Module
open scoped Manifold Topology ContDiff

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace G] {I : ModelWithCorners ℝ E H}
  {K : ModelWithCorners ℝ F G} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M] [IsManifold K ∞ N]
  {ξ : Π x : M, Submodule ℝ (TangentSpace I x)} {ξ' : Π y : N, Submodule ℝ (TangentSpace K y)}

namespace PartialDiffeomorph

open TauCeti

variable [CompleteSpace F]

omit [I.Boundaryless] [T2Space M] [SecondCountableTopology M] in
/-- **First-order agreement on the source of `Ψ`.** Let `U` be the source of `Ψ`, with inclusion
`ι`, and let `z ∈ U` be a point at which `dΨ` carries the first-order data of `ξ` to those of `ξ'`.
Then the Levi forms of the restriction `ξ|_U` and of the pullback of `ξ'` along `Ψ ∘ ι`, which agree
at `z`, agree there too, read in the common contact line. -/
private theorem distributionLeviForm_comap_mfderiv_comp_subtypeVal
    (Ψ : PartialDiffeomorph I K M N ∞) (hξ : IsContMDiffDistribution I ∞ (finrank ℝ E - 1) ξ)
    (hξ' : IsContMDiffDistribution K ∞ (finrank ℝ F - 1) ξ')
    {z : (⟨Ψ.source, Ψ.open_source⟩ : Opens M)}
    (hz : ξ z = (ξ' (Ψ z)).comap (mfderiv I K Ψ z).toLinearMap)
    (hΨL : ∀ u v : ξ z,
      distributionLeviForm ξ' (Ψ z) ((mfderiv I K Ψ z).toLinearMap.restrict hz.le u)
          ((mfderiv I K Ψ z).toLinearMap.restrict hz.le v) =
        (ξ z).mapQ (ξ' (Ψ z)) (mfderiv I K Ψ z).toLinearMap hz.le (distributionLeviForm ξ z u v))
    (hK : (ξ' ((Ψ ∘ Subtype.val) z)).comap (mfderiv I K (Ψ ∘ Subtype.val) z).toLinearMap =
      (ξ z).comap (mfderiv I I Subtype.val z).toLinearMap)
    (u v : (ξ z).comap (mfderiv I I Subtype.val z).toLinearMap) :
    distributionLeviForm (fun y : (⟨Ψ.source, Ψ.open_source⟩ : Opens M) ↦
        (ξ' ((Ψ ∘ Subtype.val) y)).comap (mfderiv I K (Ψ ∘ Subtype.val) y).toLinearMap) z
        (Submodule.inclusion hK.ge u) (Submodule.inclusion hK.ge v) =
      Submodule.factor hK.ge (distributionLeviForm (fun y : (⟨Ψ.source, Ψ.open_source⟩ : Opens M) ↦
        (ξ y).comap (mfderiv I I Subtype.val y).toLinearMap) z u v) := by
  let U : Opens M := ⟨Ψ.source, Ψ.open_source⟩
  let ξ₀ : Π y : U, Submodule ℝ (TangentSpace I y) :=
    fun y ↦ (ξ y).comap (mfderiv I I Subtype.val y).toLinearMap
  let ξ₁ : Π y : U, Submodule ℝ (TangentSpace I y) :=
    fun y ↦ (ξ' ((Ψ ∘ Subtype.val) y)).comap (mfderiv I K (Ψ ∘ Subtype.val) y).toLinearMap
  have hι := isLocalDiffeomorph_subtype_val (I := I) (n := ∞) (U := U) z
  have hf := hι.comp (hg := Ψ.isLocalDiffeomorphAt I K ∞ z.property)
  have h2 : (2 : ℕ∞ω) ≤ ∞ := by simp
  -- Naturality of the Levi form under `Ψ ∘ ι` and under `ι`.
  have h₁ := distributionLeviForm_mfderivRestrictEquiv hξ' (by simp) hf h2 (D := ξ₁)
    (.of_forall fun _ ↦ rfl) (Submodule.inclusion hK.ge u) (Submodule.inclusion hK.ge v)
  have h₀ := distributionLeviForm_mfderivRestrictEquiv hξ (by simp) hι h2 (D := ξ₀)
    (.of_forall fun _ ↦ rfl) u v
  set eι := hι.mfderivRestrictEquiv (D := ξ₀) (D' := ξ) (zero_lt_two.trans_le h2).ne' rfl
  -- Through `ι`, the vectors of the pullback at `z` are those of `ξ z`, and `d(Ψ ∘ ι)_z` is `dΨ_z`.
  have he (w : (ξ z).comap (mfderiv I I Subtype.val z).toLinearMap) :
      hf.mfderivRestrictEquiv (D := ξ₁) (D' := ξ') (zero_lt_two.trans_le h2).ne' rfl
          (Submodule.inclusion hK.ge w) =
        (mfderiv I K Ψ z).toLinearMap.restrict hz.le (eι w) := by
    refine Subtype.ext ?_
    rw [IsLocalDiffeomorphAt.coe_mfderivRestrictEquiv_apply, LinearMap.coe_restrict_apply,
      IsLocalDiffeomorphAt.coe_mfderivRestrictEquiv_apply, ContinuousLinearMap.coe_coe,
      Manifold.mfderiv_subtype_val_apply, Submodule.coe_inclusion,
      Manifold.mfderiv_comp_subtype_val_apply]
  have hq (a : TangentSpace I z ⧸ (ξ z).comap (mfderiv I I Subtype.val z).toLinearMap) :
      hf.mfderivQuotientEquiv (D := ξ₁) (D' := ξ') (zero_lt_two.trans_le h2).ne' rfl
          (Submodule.factor hK.ge a) =
        (ξ z).mapQ (ξ' (Ψ z)) (mfderiv I K Ψ z).toLinearMap hz.le
          (hι.mfderivQuotientEquiv (D := ξ₀) (D' := ξ) (zero_lt_two.trans_le h2).ne' rfl a) := by
    induction a using Submodule.Quotient.induction_on with
    | H w =>
      have h := Submodule.factor_mk hK.ge w
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply] at h
      rw [h, IsLocalDiffeomorphAt.mfderivQuotientEquiv_mk,
        IsLocalDiffeomorphAt.mfderivQuotientEquiv_mk, Submodule.mapQ_apply,
        ContinuousLinearMap.coe_coe, Manifold.mfderiv_subtype_val_apply,
        Manifold.mfderiv_comp_subtype_val_apply]
  refine (hf.mfderivQuotientEquiv (D := ξ₁) (D' := ξ') (zero_lt_two.trans_le h2).ne'
    rfl).injective (h₁.symm.trans ?_)
  rw [he, he]
  refine (hΨL (eι u) (eι v)).trans ?_
  rw [h₀, hq]

omit [FiniteDimensional ℝ E] [CompleteSpace F] [I.Boundaryless] [IsManifold I ∞ M]
  [T2Space M] [SecondCountableTopology M] [IsManifold K ∞ N] in
/-- **Correcting `Ψ` by a partial diffeomorphism of its source.** Let `Θ` be a partial
diffeomorphism of the source `U` of `Ψ`, whose source contains the points of `S` and which fixes
them, and whose differential carries `ξ` onto the pullback of `ξ'` along `Ψ`. Then `Θ`, read in
`M` and followed by `Ψ`, agrees with `Ψ` on `S` and its differential carries `ξ` onto `ξ'`. If
moreover the differential of `Θ` induces the identity on the contact lines along `S`, and that of
`Ψ` carries `ξ` into `ξ'` there, then the corrected map induces the same map of contact lines as
`Ψ` along `S`. Along `S` the differential of the corrected map is that of `Ψ` after that of
`Θ`. -/
private theorem exists_eqOn_map_mfderiv_eq_of_opens (Ψ : PartialDiffeomorph I K M N ∞) {S : Set M}
    (hS : S ⊆ Ψ.source) (hΨξ : ∀ x ∈ S, ξ x ≤ (ξ' (Ψ x)).comap (mfderiv I K Ψ x).toLinearMap)
    (Θ : PartialDiffeomorph I I (⟨Ψ.source, Ψ.open_source⟩ : Opens M)
      (⟨Ψ.source, Ψ.open_source⟩ : Opens M) ∞)
    (hsrc : Subtype.val ⁻¹' S ⊆ Θ.source) (hfix : ∀ y ∈ Subtype.val ⁻¹' S, Θ y = y)
    (hΘ : ∀ y ∈ Θ.source, (ξ y).map (mfderiv I I Θ y).toLinearMap =
      (ξ' (Ψ (Θ y))).comap (mfderiv I K Ψ (Θ y)).toLinearMap)
    (hΘS : ∀ y ∈ Subtype.val ⁻¹' S, ∀ v, (ξ y).mkQ (mfderiv I I Θ y v) = (ξ y).mkQ v) :
    ∃ φ : PartialDiffeomorph I K M N ∞, S ⊆ φ.source ∧ EqOn φ Ψ S ∧
      (∀ x ∈ φ.source, (ξ x).map (mfderiv I K φ x).toLinearMap = ξ' (φ x)) ∧
      (∀ x ∈ S, ∀ v, (ξ' (Ψ x)).mkQ (mfderiv I K φ x v) = (ξ' (Ψ x)).mkQ (mfderiv I K Ψ x v)) ∧
      ∀ x (hx : x ∈ S) v, mfderiv I K φ x v = mfderiv I K Ψ x (mfderiv I I Θ ⟨x, hS hx⟩ v) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨Ψ.restrOpen ∅ isOpen_empty, by simp, by simp, fun x hx ↦ by simp at hx,
      fun x hx ↦ by simp at hx, fun x hx ↦ by simp at hx⟩
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hU : Nonempty (⟨Ψ.source, Ψ.open_source⟩ : Opens M) := ⟨⟨x₀, hS hx₀⟩⟩
  set Φ := Θ.liftOpens hU
  have hΦS (x : M) (hx : x ∈ S) : Φ x = x :=
    (Θ.liftOpens_apply_coe ⟨x, hS hx⟩).trans (congrArg Subtype.val (hfix ⟨x, hS hx⟩ hx))
  -- Along `S` the chain rule computes the differential of `Ψ ∘ Φ`.
  have hdφ (x : M) (hx : x ∈ S) (v : TangentSpace I x) :
      mfderiv I K (Φ.trans Ψ) x v = mfderiv I K Ψ x (mfderiv I I Θ ⟨x, hS hx⟩ v) := by
    have hΦd : MDifferentiableAt I I Φ x := Φ.mdifferentiableAt hn (by
      rw [PartialDiffeomorph.liftOpens_source]; exact ⟨⟨x, hS hx⟩, hsrc hx, rfl⟩)
    have hΨd : MDifferentiableAt I K Ψ (Φ x) :=
      Ψ.mdifferentiableAt hn (by rw [hΦS x hx]; exact hS hx)
    rw [PartialDiffeomorph.coe_trans, mfderiv_comp_apply x hΨd hΦd,
      Θ.mfderiv_liftOpens_apply_coe ⟨x, hS hx⟩ v, hΦS x hx]
  refine ⟨Φ.trans Ψ, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx v ↦ ?_, hdφ⟩
  · rw [PartialDiffeomorph.trans_source, PartialDiffeomorph.liftOpens_source]
    exact ⟨⟨⟨x, hS hx⟩, hsrc hx, rfl⟩, by rw [mem_preimage, hΦS x hx]; exact hS hx⟩
  · rw [PartialDiffeomorph.coe_trans, comp_apply, hΦS x hx]
  rotate_left
  · -- At `x ∈ S` the differential of `Φ` moves `v` by a vector of `ξ x`, which `dΨ` carries into
    -- `ξ' (Ψ x)`.
    rw [hdφ x hx v]
    have h := hΨξ x hx ((Submodule.Quotient.eq _).1 (hΘS ⟨x, hS hx⟩ hx v))
    rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe] at h
    refine (Submodule.Quotient.eq _).2 ?_
    -- `dΘ v` lies in the tangent space of `U`, which is that of `M`, so `map_sub` is stated
    -- across the two and closes the goal only up to this identification.
    convert h using 1
    exact (map_sub _ _ _).symm
  rw [PartialDiffeomorph.trans_source, PartialDiffeomorph.liftOpens_source] at hx
  obtain ⟨⟨y, hy, rfl⟩, -⟩ := hx
  have hΦy : Φ y = Θ y := Θ.liftOpens_apply_coe y
  -- On the source of `Ψ`, the differential of `Φ` is that of `Θ`.
  have hdΦ : (ξ y).map (mfderiv I I Φ y).toLinearMap =
      (ξ' (Ψ (Θ y))).comap (mfderiv I K Ψ (Θ y)).toLinearMap := by
    rw [← hΘ y hy]
    congr 1
    exact LinearMap.ext (Θ.mfderiv_liftOpens_apply_coe y)
  have hΦd : MDifferentiableAt I I Φ y := Φ.mdifferentiableAt hn (by
    rw [PartialDiffeomorph.liftOpens_source]; exact ⟨y, hy, rfl⟩)
  have hΨd : MDifferentiableAt I K Ψ (Φ y) := Ψ.mdifferentiableAt hn (hΦy ▸ (Θ y).property)
  rw [PartialDiffeomorph.coe_trans, mfderiv_comp (y : M) hΨd hΦd,
    ContinuousLinearMap.toLinearMap_comp, Submodule.map_comp, hdΦ, comp_apply, hΦy]
  -- Since `dΨ` is surjective at `Θ y`, it carries the preimage of `ξ' (Ψ (Θ y))` onto it.
  exact Submodule.map_comap_eq_of_surjective
    (Ψ.isInvertible_mfderiv hn (Θ y).property).surjective _

omit [I.Boundaryless] [T2Space M] [SecondCountableTopology M] [CompleteSpace F] in
/-- On the source `U` of `Ψ`, with inclusion `ι`, the pullback of a smooth hyperplane field `ξ'`
along `Ψ ∘ ι` is a smooth hyperplane field, when the source is nonempty. -/
private theorem isContMDiffDistribution_comap_mfderiv_comp_subtypeVal
    (Ψ : PartialDiffeomorph I K M N ∞) (hξ' : IsContMDiffDistribution K ∞ (finrank ℝ F - 1) ξ')
    {x₀ : M} (hx₀ : x₀ ∈ Ψ.source) :
    IsContMDiffDistribution I ∞ (finrank ℝ E - 1)
      (fun y : (⟨Ψ.source, Ψ.open_source⟩ : Opens M) ↦
        (ξ' ((Ψ ∘ Subtype.val) y)).comap (mfderiv I K (Ψ ∘ Subtype.val) y).toLinearMap) := by
  -- The differential of `Ψ` at `x₀` identifies `E` with `F`.
  obtain ⟨e, -⟩ := Ψ.isInvertible_mfderiv (by simp) hx₀
  have hEF : finrank ℝ F = finrank ℝ E := e.toLinearEquiv.finrank_eq.symm
  have hf : IsLocalDiffeomorph I K ∞ (Ψ ∘ (Subtype.val : (⟨Ψ.source, Ψ.open_source⟩ : Opens M) → M))
    := fun z ↦ (isLocalDiffeomorph_subtype_val (I := I) (n := ∞) z).comp
      (hg := Ψ.isLocalDiffeomorphAt I K ∞ z.property)
  have h := hξ'.comap_mfderiv_of_isLocalDiffeomorph hf (by simp)
  rwa [hEF] at h

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M] [IsManifold K ∞ N] [CompleteSpace F] in
/-- At a point `z` of the source `U` of `Ψ` where `ξ` is the preimage of `ξ'` under `dΨ`, the
restriction of `ξ` to `U` and the pullback of `ξ'` along `Ψ ∘ ι` agree. -/
private theorem comap_mfderiv_comp_subtypeVal_eq (Ψ : PartialDiffeomorph I K M N ∞)
    {z : (⟨Ψ.source, Ψ.open_source⟩ : Opens M)}
    (hz : ξ z = (ξ' (Ψ z)).comap (mfderiv I K Ψ z).toLinearMap) :
    (ξ' ((Ψ ∘ Subtype.val) z)).comap (mfderiv I K (Ψ ∘ Subtype.val) z).toLinearMap =
      (ξ z).comap (mfderiv I I Subtype.val z).toLinearMap := by
  ext w
  rw [Submodule.mem_comap, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.coe_coe, Manifold.mfderiv_comp_subtype_val_apply,
    Manifold.mfderiv_subtype_val_apply, hz]
  -- Both sides say that `dΨ_z w ∈ ξ' (Ψ z)`, the tangent spaces of `U` and `M` at `z` being `E`.
  exact Iff.rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M] [IsManifold K ∞ N] [CompleteSpace F] in
/-- A partial diffeomorphism `Θ` of the source `U` of `Ψ` whose differential carries the
restriction of `ξ` to `U` onto the pullback of `ξ'` along `Ψ ∘ ι` carries `ξ` onto the preimage of
`ξ'` under `dΨ`. -/
private theorem map_mfderiv_eq_comap_of_map_mfderiv_eq (Ψ : PartialDiffeomorph I K M N ∞)
    (Θ : PartialDiffeomorph I I (⟨Ψ.source, Ψ.open_source⟩ : Opens M)
      (⟨Ψ.source, Ψ.open_source⟩ : Opens M) ∞) {y : (⟨Ψ.source, Ψ.open_source⟩ : Opens M)}
    (hy : ((ξ y).comap (mfderiv I I Subtype.val y).toLinearMap).map (mfderiv I I Θ y).toLinearMap =
      (ξ' ((Ψ ∘ Subtype.val) (Θ y))).comap
        (mfderiv I K (Ψ ∘ Subtype.val) (Θ y)).toLinearMap) :
    (ξ y).map (mfderiv I I Θ y).toLinearMap =
      (ξ' (Ψ (Θ y))).comap (mfderiv I K Ψ (Θ y)).toLinearMap := by
  rw [← Submodule.comap_mfderiv_subtype_val (ξ y), hy]
  ext w
  rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, Manifold.mfderiv_comp_subtype_val_apply]
  -- Both sides say that `dΨ w ∈ ξ' (Ψ (Θ y))`, the tangent spaces of `U` and `M` being `E`.
  exact Iff.rfl

/-- **Correcting a partial diffeomorphism to a contactomorphism of hyperplane fields.** Let `Ψ` be
a partial diffeomorphism from `M` to `N`, with `M` finite-dimensional, boundaryless, Hausdorff and
second countable, let `ξ` and `ξ'` be smooth hyperplane fields on `M` and `N`, and let `S` be a set
of points of the source of `Ψ` at which the Levi form of `ξ` is nondegenerate. Suppose that at
every `x ∈ S` the differential of `Ψ` carries the first-order data of `ξ` to those of `ξ'`:
`ξ x` is the preimage of `ξ' (Ψ x)` under `dΨ_x`, and `L_ξ' (dΨ u, dΨ v)` is the image of
`L_ξ (u, v)` under the map of contact lines `T_x M ⧸ ξ x → T_(Ψ x) N ⧸ ξ' (Ψ x)` induced by
`dΨ_x`, for `u` and `v` in `ξ x`. Then there is a partial diffeomorphism `φ` from `M` to `N` whose
source contains `S`, which agrees with `Ψ` on `S` and whose differential carries `ξ` onto `ξ'` at
every point of its source. Along `S` it induces the same map of contact lines as `Ψ`:
`dφ_x v = dΨ_x v` modulo `ξ' (Ψ x)` for every `x ∈ S`. No contact form, coorientation or
compactness is assumed. -/
theorem exists_eqOn_map_mfderiv_eq (Ψ : PartialDiffeomorph I K M N ∞)
    (hξ : IsContMDiffDistribution I ∞ (finrank ℝ E - 1) ξ)
    (hξ' : IsContMDiffDistribution K ∞ (finrank ℝ F - 1) ξ') {S : Set M} (hS : S ⊆ Ψ.source)
    (hξS : ∀ x ∈ S, Bijective (distributionLeviForm ξ x))
    (hΨξ : ∀ x ∈ S, ξ x = (ξ' (Ψ x)).comap (mfderiv I K Ψ x).toLinearMap)
    (hΨL : ∀ x (hx : x ∈ S) (u v : ξ x),
      distributionLeviForm ξ' (Ψ x) ((mfderiv I K Ψ x).toLinearMap.restrict (hΨξ x hx).le u)
          ((mfderiv I K Ψ x).toLinearMap.restrict (hΨξ x hx).le v) =
        (ξ x).mapQ (ξ' (Ψ x)) (mfderiv I K Ψ x).toLinearMap (hΨξ x hx).le
          (distributionLeviForm ξ x u v)) :
    ∃ φ : PartialDiffeomorph I K M N ∞, S ⊆ φ.source ∧ EqOn φ Ψ S ∧
      (∀ x ∈ φ.source, (ξ x).map (mfderiv I K φ x).toLinearMap = ξ' (φ x)) ∧
      ∀ x ∈ S, ∀ v, (ξ' (Ψ x)).mkQ (mfderiv I K φ x v) = (ξ' (Ψ x)).mkQ (mfderiv I K Ψ x v) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨Ψ.restrOpen ∅ isOpen_empty, by simp, by simp, fun x hx ↦ by simp at hx,
      fun x hx ↦ by simp at hx⟩
  -- On the source `U` of `Ψ`, compare the restriction `ξ|_U` of `ξ` with the pullback of `ξ'`
  -- along `Ψ ∘ ι`, where `ι : U → M` is the inclusion. The two agree to first order along `S`.
  let U : Opens M := ⟨Ψ.source, Ψ.open_source⟩
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  have hK (z : U) (hz : z ∈ Subtype.val ⁻¹' S) := Ψ.comap_mfderiv_comp_subtypeVal_eq (hΨξ z hz)
  obtain ⟨Θ, hsrc, -, hfix, hΘ, hΘS⟩ :=
    IsContMDiffDistribution.exists_partialDiffeomorph_map_mfderiv_eq_of_distributionLeviForm_eq
      (hξ.comap_mfderiv_subtypeVal U)
      (Ψ.isContMDiffDistribution_comap_mfderiv_comp_subtypeVal hξ' (hS hx₀))
      (K := Subtype.val ⁻¹' S)
      (fun z hz ↦ (bijective_distributionLeviForm_iff_of_isLocalDiffeomorphAt hξ (by simp)
        (isLocalDiffeomorph_subtype_val (I := I) (n := ∞) z) (by simp)
        (.of_forall fun _ ↦ rfl)).1 (hξS z hz)) hK
      fun z hz ↦ distributionLeviForm_comap_mfderiv_comp_subtypeVal Ψ hξ hξ' (hΨξ z hz)
        (hΨL z hz) (hK z hz)
  -- Read `Θ` in `M`, and correct `Ψ` to `φ = Ψ ∘ Θ`. Along `S`, `Θ` induces the identity on the
  -- contact lines of `ξ`, the tangent spaces of `U` and `M` being the same.
  refine (Ψ.exists_eqOn_map_mfderiv_eq_of_opens hS (fun x hx ↦ (hΨξ x hx).le) Θ hsrc hfix
    (fun y hy ↦ Ψ.map_mfderiv_eq_comap_of_map_mfderiv_eq Θ (hΘ y hy))
    fun z hz v ↦ (Submodule.Quotient.eq _).2 ?_).imp
      fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  have h := (Submodule.Quotient.eq _).1 (hΘS z hz v)
  rwa [Submodule.mem_comap, ContinuousLinearMap.coe_coe,
    Manifold.mfderiv_subtype_val_apply] at h

end PartialDiffeomorph

namespace TauCeti.SmoothEmbedding

variable {E' H' Q : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q] [Nonempty Q]
  [FiniteDimensional ℝ F] [K.Boundaryless] [T2Space N] [SecondCountableTopology N]

/-- **Contact neighbourhood germs of hyperplane fields with prescribed first-order data.** Let
`i : Q → M` be a smooth embedding of a nonempty manifold and `g : Q → N` a smooth map inducing the
topology of `Q`, where `Q`, `M` and `N` are finite-dimensional and boundaryless, and `M` and `N`
are Hausdorff and second countable. Let `ξ` and `ξ'` be smooth hyperplane fields on `M` and `N`,
with the Levi form of `ξ` nondegenerate along `i(Q)`. Let `A q : T_{i q} M → T_{g q} N` be linear
isomorphisms, smooth in tangent coordinates, with `A q ∘ d i_q = d g_q`, such that `ξ (i q)` is the
preimage of `ξ' (g q)` under `A q` and `L_ξ' (A q u, A q v)` is the image of `L_ξ (u, v)` under
the map of contact lines induced by `A q`, for `u` and `v` in `ξ (i q)`. Then there is a partial
diffeomorphism `φ` from `M` to `N` whose source contains `i(Q)`, with `φ ∘ i = g`, whose
differential carries `ξ` onto `ξ'` at every point of its source, and which induces the map of
contact lines given by `A` along `i(Q)`: `dφ_(i q) v = A q v` modulo `ξ' (g q)`. No contact form,
coorientation or compactness is needed. -/
theorem exists_partialDiffeomorph_comp_eq_map_mfderiv_eq (i : SmoothEmbedding J I ∞ Q M)
    (hξ : IsContMDiffDistribution I ∞ (finrank ℝ E - 1) ξ)
    (hξ' : IsContMDiffDistribution K ∞ (finrank ℝ F - 1) ξ')
    (hξi : ∀ q, Bijective (distributionLeviForm ξ (i q)))
    {g : Q → N} (hg : ContMDiff J K ∞ g) (hgi : Topology.IsInducing g)
    {A : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (g q)}
    (hA : ∀ q, ContMDiffAt J 𝓘(ℝ, E →L[ℝ] F) ∞ (inTangentCoordinates I K i g A q) q)
    (hAinv : ∀ q, (A q).IsInvertible)
    (hAi : ∀ q, (A q).comp (mfderiv J I i q) = mfderiv J K g q)
    (hAξ : ∀ q, ξ (i q) = (ξ' (g q)).comap (A q).toLinearMap)
    (hAL : ∀ q (u v : ξ (i q)),
      distributionLeviForm ξ' (g q) ((A q).toLinearMap.restrict (hAξ q).le u)
          ((A q).toLinearMap.restrict (hAξ q).le v) =
        (ξ (i q)).mapQ (ξ' (g q)) (A q).toLinearMap (hAξ q).le
          (distributionLeviForm ξ (i q) u v)) :
    ∃ φ : PartialDiffeomorph I K M N ∞, range i ⊆ φ.source ∧ ⇑φ ∘ i = g ∧
      (∀ x ∈ φ.source, (ξ x).map (mfderiv I K φ x).toLinearMap = ξ' (φ x)) ∧
      ∀ q v, (ξ' (g q)).mkQ (mfderiv I K φ (i q) v) = (ξ' (g q)).mkQ (A q v) := by
  -- Realize `A` as the differential of a partial diffeomorphism `Ψ`, then correct `Ψ`.
  obtain ⟨Ψ, hsrc, -, -, hval, hd⟩ := i.exists_partialDiffeomorph_mfderiv_eq hg hgi hA hAinv hAi
    isOpen_univ (subset_univ _) isOpen_univ (subset_univ _)
  obtain rfl : g = Ψ ∘ i := funext fun q ↦ (hval q).symm
  obtain rfl : A = fun q ↦ mfderiv I K Ψ (i q) := funext fun q ↦ (hd q).symm
  obtain ⟨φ, hφS, hφΨ, hφ, hφL⟩ := Ψ.exists_eqOn_map_mfderiv_eq hξ hξ' hsrc
    (by rintro _ ⟨q, rfl⟩; exact hξi q) (by rintro _ ⟨q, rfl⟩; exact hAξ q)
    (by rintro _ ⟨q, rfl⟩ u v; exact hAL q u v)
  exact ⟨φ, hφS, funext fun q ↦ hφΨ (mem_range_self q), hφ,
    fun q v ↦ hφL (i q) (mem_range_self q) v⟩

omit [K.Boundaryless] [T2Space N] [SecondCountableTopology N] in
/-- **Correcting a partial diffeomorphism along a closed isotropic submanifold.** The case of
`PartialDiffeomorph.exists_eqOn_map_mfderiv_eq` in which `S` is the closed image of an embedding
`i` isotropic for `ξ`: the correction of `Ψ` can then be chosen with the differential of `Ψ` on the
contact hyperplanes along `i(Q)`, as Gray's isotopy is corrected to have identity differential
there. -/
private theorem exists_partialDiffeomorph_map_mfderiv_eq_mfderiv_apply_eq_mfderiv_apply
    (Ψ : PartialDiffeomorph I K M N ∞) (i : SmoothEmbedding J I ∞ Q M) (hic : IsClosed (range i))
    (hi : IsHorizontalMap J ξ i) (hξ : IsContMDiffDistribution I ∞ (finrank ℝ E - 1) ξ)
    (hξ' : IsContMDiffDistribution K ∞ (finrank ℝ F - 1) ξ') (hS : range i ⊆ Ψ.source)
    (hξS : ∀ x ∈ range i, Bijective (distributionLeviForm ξ x))
    (hΨξ : ∀ x ∈ range i, ξ x = (ξ' (Ψ x)).comap (mfderiv I K Ψ x).toLinearMap)
    (hΨL : ∀ x (hx : x ∈ range i) (u v : ξ x),
      distributionLeviForm ξ' (Ψ x) ((mfderiv I K Ψ x).toLinearMap.restrict (hΨξ x hx).le u)
          ((mfderiv I K Ψ x).toLinearMap.restrict (hΨξ x hx).le v) =
        (ξ x).mapQ (ξ' (Ψ x)) (mfderiv I K Ψ x).toLinearMap (hΨξ x hx).le
          (distributionLeviForm ξ x u v)) :
    ∃ φ : PartialDiffeomorph I K M N ∞, range i ⊆ φ.source ∧ EqOn φ Ψ (range i) ∧
      (∀ x ∈ φ.source, (ξ x).map (mfderiv I K φ x).toLinearMap = ξ' (φ x)) ∧
      (∀ x ∈ range i, ∀ v,
        (ξ' (Ψ x)).mkQ (mfderiv I K φ x v) = (ξ' (Ψ x)).mkQ (mfderiv I K Ψ x v)) ∧
      ∀ q, ∀ v ∈ ξ (i q), mfderiv I K φ (i q) v = mfderiv I K Ψ (i q) v := by
  -- On the source `U` of `Ψ`, compare the restriction `ξ|_U` of `ξ` with the pullback of `ξ'`
  -- along `Ψ ∘ ι`, along the corestriction `iU` of `i` to `U`.
  let U : Opens M := ⟨Ψ.source, Ψ.open_source⟩
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  have hiU (q : Q) : i q ∈ U := hS (mem_range_self q)
  set iU := i.codRestrict U hiU
  have hiUq (q : Q) : iU q = ⟨i q, hiU q⟩ := Subtype.ext (i.val_codRestrict_apply U hiU q)
  have hpre : Subtype.val ⁻¹' range i = range iU := i.preimage_val_range_eq_range_codRestrict U hiU
  have hiUS (q : Q) : (iU q : M) ∈ range i := ⟨q, (i.val_codRestrict_apply U hiU q).symm⟩
  have hiUh : IsHorizontalMap J (fun y : U ↦ (ξ y).comap (mfderiv I I Subtype.val y).toLinearMap)
      iU := isHorizontalMap_iff.2 fun q v ↦ by
    rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, Manifold.mfderiv_subtype_val_apply,
      i.mfderiv_codRestrict_apply U hiU q v, hiUq]
    exact hi.mfderiv_mem q v
  have hK (q : Q) := Ψ.comap_mfderiv_comp_subtypeVal_eq (hΨξ _ (hiUS q))
  have hξU := hξ.comap_mfderiv_subtypeVal U
  obtain ⟨Θ, hΘsrc, -, hfix, hΘ, hΘS, hΘd⟩ :=
    hξU.exists_partialDiffeomorph_map_mfderiv_eq_mfderiv_apply_eq_self_of_distributionLeviForm_eq
      (Ψ.isContMDiffDistribution_comap_mfderiv_comp_subtypeVal hξ' (hiU (Classical.arbitrary Q)))
      iU (hpre ▸ hic.preimage continuous_subtypeVal) hiUh
      (fun q ↦ (bijective_distributionLeviForm_iff_of_isLocalDiffeomorphAt hξ (by simp)
        (isLocalDiffeomorph_subtype_val (I := I) (n := ∞) (iU q)) (by simp)
        (.of_forall fun _ ↦ rfl)).1 (hξS _ (hiUS q))) hK
      fun q ↦ Ψ.distributionLeviForm_comap_mfderiv_comp_subtypeVal hξ hξ' (hΨξ _ (hiUS q))
        (hΨL _ (hiUS q)) (hK q)
  -- Read `Θ` in `M`, and correct `Ψ` to `φ = Ψ ∘ Θ`.
  obtain ⟨φ, hφS, hφΨ, hφ, hφL, hφd⟩ := Ψ.exists_eqOn_map_mfderiv_eq_of_opens hS
    (fun x hx ↦ (hΨξ x hx).le) Θ (hpre ▸ hΘsrc) (by rw [hpre]; rintro _ ⟨q, rfl⟩; exact hfix q)
    (fun y hy ↦ Ψ.map_mfderiv_eq_comap_of_map_mfderiv_eq Θ (hΘ y hy)) (by
      rw [hpre]
      rintro _ ⟨q, rfl⟩ v
      refine (Submodule.Quotient.eq _).2 ?_
      have h := (Submodule.Quotient.eq _).1 (hΘS q v)
      rwa [Submodule.mem_comap, ContinuousLinearMap.coe_coe,
        Manifold.mfderiv_subtype_val_apply] at h)
  refine ⟨φ, hφS, hφΨ, hφ, hφL, fun q v hv ↦ ?_⟩
  -- Along `i(Q)` the differential of `Θ` is the identity on `ξ`; it is stated at `iU q`, whose
  -- value is `i q` only propositionally, and transported along `hiUq`.
  have h : ∀ v ∈ (ξ (iU q)).comap (mfderiv I I Subtype.val (iU q)).toLinearMap,
      mfderiv I I Θ (iU q) v = v := hΘd q
  rw [hiUq] at h
  rw [hφd (i q) (mem_range_self q) v, h v (Submodule.mem_comap.2 ?_)]
  rw [ContinuousLinearMap.coe_coe]
  convert hv using 1
  exact Manifold.mfderiv_subtype_val_apply _ _

/-- **Contact neighbourhood germs with prescribed differential on the contact hyperplanes along a
closed isotropic submanifold.** In the setting of
`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_map_mfderiv_eq`, suppose moreover that
`i(Q)` is closed in `M` and isotropic for `ξ`. Then `φ` can be chosen so that its differential at
every point `i q` agrees with `A q` on the contact hyperplane `ξ (i q)`, and not only modulo
`ξ' (g q)`. No contact form, coorientation or compactness is needed. -/
theorem exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_mfderiv_apply_eq
    (i : SmoothEmbedding J I ∞ Q M) (hic : IsClosed (range i)) (hi : IsHorizontalMap J ξ i)
    (hξ : IsContMDiffDistribution I ∞ (finrank ℝ E - 1) ξ)
    (hξ' : IsContMDiffDistribution K ∞ (finrank ℝ F - 1) ξ')
    (hξi : ∀ q, Bijective (distributionLeviForm ξ (i q)))
    {g : Q → N} (hg : ContMDiff J K ∞ g) (hgi : Topology.IsInducing g)
    {A : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (g q)}
    (hA : ∀ q, ContMDiffAt J 𝓘(ℝ, E →L[ℝ] F) ∞ (inTangentCoordinates I K i g A q) q)
    (hAinv : ∀ q, (A q).IsInvertible)
    (hAi : ∀ q, (A q).comp (mfderiv J I i q) = mfderiv J K g q)
    (hAξ : ∀ q, ξ (i q) = (ξ' (g q)).comap (A q).toLinearMap)
    (hAL : ∀ q (u v : ξ (i q)),
      distributionLeviForm ξ' (g q) ((A q).toLinearMap.restrict (hAξ q).le u)
          ((A q).toLinearMap.restrict (hAξ q).le v) =
        (ξ (i q)).mapQ (ξ' (g q)) (A q).toLinearMap (hAξ q).le
          (distributionLeviForm ξ (i q) u v)) :
    ∃ φ : PartialDiffeomorph I K M N ∞, range i ⊆ φ.source ∧ ⇑φ ∘ i = g ∧
      (∀ x ∈ φ.source, (ξ x).map (mfderiv I K φ x).toLinearMap = ξ' (φ x)) ∧
      (∀ q v, (ξ' (g q)).mkQ (mfderiv I K φ (i q) v) = (ξ' (g q)).mkQ (A q v)) ∧
      ∀ q, ∀ v ∈ ξ (i q), mfderiv I K φ (i q) v = A q v := by
  -- Realize `A` as the differential of a partial diffeomorphism `Ψ`, then correct `Ψ`.
  obtain ⟨Ψ, hsrc, -, -, hval, hd⟩ := i.exists_partialDiffeomorph_mfderiv_eq hg hgi hA hAinv hAi
    isOpen_univ (subset_univ _) isOpen_univ (subset_univ _)
  obtain rfl : g = Ψ ∘ i := funext fun q ↦ (hval q).symm
  obtain rfl : A = fun q ↦ mfderiv I K Ψ (i q) := funext fun q ↦ (hd q).symm
  obtain ⟨φ, hφS, hφΨ, hφ, hφL, hφd⟩ :=
    exists_partialDiffeomorph_map_mfderiv_eq_mfderiv_apply_eq_mfderiv_apply Ψ i hic hi hξ hξ' hsrc
      (by rintro _ ⟨q, rfl⟩; exact hξi q) (by rintro _ ⟨q, rfl⟩; exact hAξ q)
      (by rintro _ ⟨q, rfl⟩ u v; exact hAL q u v)
  exact ⟨φ, hφS, funext fun q ↦ hφΨ (mem_range_self q), hφ,
    fun q v ↦ hφL (i q) (mem_range_self q) v, hφd⟩

/-- **Contact neighbourhood germs of hyperplane fields extending a map, characterized.** Along a
smooth embedding `i : Q → M` of a nonempty manifold, where the Levi form of the smooth hyperplane
field `ξ` is nondegenerate along `i(Q)`, a map `g : Q → N` extends to a partial diffeomorphism `φ`
from a neighbourhood of `i(Q)`, `φ ∘ i = g`, whose differential carries `ξ` onto the smooth
hyperplane field `ξ'` at every point of its source, exactly when `g` is smooth and induces the
topology of `Q`, and the differential of `g` extends along `i` to linear isomorphisms
`A q : T_{i q} M → T_{g q} N`, smooth in tangent coordinates, such that `ξ (i q)` is the preimage
of `ξ' (g q)` under `A q` and `A q` carries the Levi form of `ξ` to that of `ξ'` through the map of
contact lines it induces. For such a `φ`, one may take `A q = d φ_{i q}`. -/
theorem exists_partialDiffeomorph_comp_eq_map_mfderiv_eq_iff (i : SmoothEmbedding J I ∞ Q M)
    (hξ : IsContMDiffDistribution I ∞ (finrank ℝ E - 1) ξ)
    (hξ' : IsContMDiffDistribution K ∞ (finrank ℝ F - 1) ξ')
    (hξi : ∀ q, Bijective (distributionLeviForm ξ (i q))) {g : Q → N} :
    (∃ φ : PartialDiffeomorph I K M N ∞, range i ⊆ φ.source ∧ ⇑φ ∘ i = g ∧
      ∀ x ∈ φ.source, (ξ x).map (mfderiv I K φ x).toLinearMap = ξ' (φ x)) ↔
      ContMDiff J K ∞ g ∧ Topology.IsInducing g ∧
        ∃ A : ∀ q, TangentSpace I (i q) →L[ℝ] TangentSpace K (g q),
          (∀ q, ContMDiffAt J 𝓘(ℝ, E →L[ℝ] F) ∞ (inTangentCoordinates I K i g A q) q) ∧
          (∀ q, (A q).IsInvertible) ∧ (∀ q, (A q).comp (mfderiv J I i q) = mfderiv J K g q) ∧
          ∃ hAξ : ∀ q, ξ (i q) = (ξ' (g q)).comap (A q).toLinearMap,
            ∀ q (u v : ξ (i q)),
              distributionLeviForm ξ' (g q) ((A q).toLinearMap.restrict (hAξ q).le u)
                  ((A q).toLinearMap.restrict (hAξ q).le v) =
                (ξ (i q)).mapQ (ξ' (g q)) (A q).toLinearMap (hAξ q).le
                  (distributionLeviForm ξ (i q) u v) := by
  refine ⟨fun ⟨φ, hsrc, hφi, hφ⟩ ↦ ?_, fun ⟨hg, hgi, A, hA, hAinv, hAi, hAξ, hAL⟩ ↦
    (i.exists_partialDiffeomorph_comp_eq_map_mfderiv_eq hξ hξ' hξi hg hgi hA hAinv hAi hAξ
      hAL).imp fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩⟩
  subst hφi
  have hiS (q : Q) : i q ∈ φ.source := hsrc (mem_range_self q)
  obtain ⟨hg, hgi, hA, hAinv, hAi⟩ := (i.exists_partialDiffeomorph_mfderiv_eq_iff
    (g := φ ∘ i) (A := fun q ↦ mfderiv I K φ (i q))).1 ⟨φ, hsrc, fun _ ↦ rfl, fun _ ↦ rfl⟩
  -- The differential of `φ` preserves Levi forms, as `φ` is a contactomorphism near `i q`.
  exact ⟨hg, hgi, fun q ↦ mfderiv I K φ (i q), hA, hAinv, hAi,
    fun q ↦ (φ.isLocalDiffeomorphAt I K ∞ (hiS q)).eq_comap_mfderiv_of_map_mfderiv_eq (by simp)
      (hφ _ (hiS q)),
    fun q u v ↦ φ.distributionLeviForm_restrict_mfderiv (hξ.of_le (by simp)) (hξ'.of_le (by simp))
      (by simp) hφ (hiS q) rfl _ u v⟩

end TauCeti.SmoothEmbedding
