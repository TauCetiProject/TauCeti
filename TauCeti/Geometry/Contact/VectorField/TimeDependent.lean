/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.VectorField.ContactLine
public import TauCeti.Geometry.Contact.Hamiltonian.TimeDependent
public import TauCeti.Geometry.Manifold.Distribution.Preserving.Opens
public import TauCeti.Geometry.Manifold.Flow.TimeDependent.Opens
import TauCeti.Geometry.Contact.Pullback
import TauCeti.Geometry.Manifold.Flow.TimeDependent.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Flow.TimeDependent.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.SmulRight

/-!
# Flows of time-dependent sections of the contact line

Let `D` be a smooth contact structure on a Hausdorff boundaryless manifold `M`, given by its
hyperplanes alone, so that its contact line `L = TM ⧸ D` may be nontrivial and `D` need not be the
kernel of any global one-form. A section of `L` is the class `[V]` of a smooth vector field `V`, and
it is the class of a unique contact vector field `X_V` (`TauCeti.contactVectorField`,
`TauCeti.IsContactDistribution.exists_preservesDistribution_sub_mem`).
For a contact form this is the contact Hamiltonian vector field of `α(V)`. This file studies the
flow of the contact vector fields `X_u = X_{V_u}` of a time-dependent section `[V_u]`, given by a
jointly smooth time-dependent vector field `V`. It is the line-valued form of the time-dependent
contact Hamiltonian flows of `TauCeti.Geometry.Contact.Hamiltonian.TimeDependent`, and needs no
coorientation.

* **Locality.** On an open subset `U` the restriction of `X_V` is the contact vector field of the
  restriction of `V` for the restricted contact structure
  (`TauCeti.IsContactDistribution.contactVectorField_restrict_opens`). If `D` is the kernel of a
  contact form `γ` on `U`, then on `U` the field `X_V` is the contact Hamiltonian vector field of
  `γ(V)`, the function representing `[V]` in the trivialization of `L` given by `γ`
  (`TauCeti.IsContactDistribution.contactVectorField_eq_contactHamiltonianVectorField_of_opens`).
* **Regularity.** The fields `(u, x) ↦ X_u(x)` are jointly smooth
  (`TauCeti.IsContactDistribution.contMDiff_contactVectorField_uncurry`): near each point they are
  contact Hamiltonian vector fields of a local contact form.
* **The flow preserves `D`.** Wherever the time-dependent flow `φ_{s,t}` of `X_u` is defined, its
  differential maps `D` onto `D`
  (`TauCeti.IsContactDistribution.map_mfderiv_timeDependentFlowOf_contactVectorField`). Over short
  times and near a point the flow stays in an open set carrying a contact form `γ`, where it
  rescales `γ`; the composition law propagates this along whole trajectories. Near a set `K` of
  zeros of all the `X_u`, each time map is a partial diffeomorphism fixing `K` and preserving `D`
  (`exists_partialDiffeomorph_map_mfderiv_eq_of_contactVectorField_eq_zero`, in the namespace
  `TauCeti.IsContactDistribution`).
* **Second-order zeros.** Suppose that in a contact form `γ` on an open subset defining `D` the
  functions `G_u = γ(V_u)` vanish together with their differentials at `p`. Then every `X_u`
  vanishes at `p` (`TauCeti.IsContactDistribution.contactVectorField_eq_zero_of_jet_eq_zero`), the
  differential of the flow at `p` preserves `γ_p`, so it induces the identity on the contact line
  (`apply_mfderiv_timeDependentFlowOf_contactVectorField_of_opens`), and the differentials
  `A(u) = dφ_{s,u}(p)` solve `A' = L_t A` for the linearization `L_t`, which takes values in `D p`
  and is determined by `dγ_p(L_t w, v) = -Hess G_t (p) (w, v)` for `v ∈ D p`
  (`hasDerivAt_mfderiv_timeDependentFlowOf_contactVectorField_iff_of_opens`, both in the namespace
  `TauCeti.IsContactDistribution`).

This is the flow which corrects the conformal symplectic normal map in the isotropic
neighbourhood theorem for contact structures whose contact line may be nontrivial. There the
section of `L` vanishes to second order along the isotropic
submanifold, so its flow fixes the submanifold and its contact line, and its normal maps are
computed in any local contact form from the Hessians of the local Hamiltonians.

## Main results

All declarations are in the namespace `TauCeti.IsContactDistribution`.

* `contactVectorField_eq_contactHamiltonianVectorField_of_opens`: in a contact form on an open
  subset, the contact vector field of a section is a contact Hamiltonian vector field.
* `contMDiff_contactVectorField_uncurry`: the contact vector fields of a time-dependent section are
  jointly smooth.
* `map_mfderiv_timeDependentFlowOf_contactVectorField`: their flow preserves the contact
  structure.
* `exists_partialDiffeomorph_map_mfderiv_eq_of_contactVectorField_eq_zero`: the time maps near a
  set of zeros.
* `apply_mfderiv_timeDependentFlowOf_contactVectorField_of_opens`,
  `hasDerivAt_mfderiv_timeDependentFlowOf_contactVectorField_iff_of_opens`: the differential of the
  flow at a second-order zero of the section.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 2.3 (contact vector fields and their flows) and Section 2.5 (the isotropic
  neighbourhood theorem).
* P. Libermann, C.-M. Marle, *Symplectic Geometry and Analytical Mechanics*, D. Reidel, 1987,
  Chapter V, Section 13 (infinitesimal automorphisms of a contact structure).
* A. Weinstein, *Neighborhood classification of isotropic embeddings*, J. Differential Geom. 16
  (1981), 125–128.
-/

public section

noncomputable section

open Bundle Filter Function Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {D : Π x : M, Submodule ℝ (TangentSpace I x)}
  {V : Π x : M, TangentSpace I x}

/-! ### Restriction to open subsets -/

omit [FiniteDimensional ℝ E] in
/-- A smooth vector field restricts to a smooth vector field on an open subset. -/
private theorem contMDiff_restrict_opens (hV : CMDiff ∞ (T% V)) (U : Opens M) :
    ContMDiff I I.tangent ∞ (fun y : U ↦ (⟨y, V y⟩ : TangentBundle I U)) := fun y ↦ by
  simpa only [Manifold.tangentSpaceOpenEquiv_symm_apply] using
    Manifold.contMDiffAt_restrictOpen_vectorField (U := U) (x := y) (hV y)

variable [T2Space M]

/-- **The contact vector field of a section restricts to open subsets.** On an open subset `U`,
the restriction of the contact vector field of `V` for a smooth contact structure `D` is the
contact vector field of the restriction of `V` for the restriction `D|_U` of `D`. -/
theorem IsContactDistribution.contactVectorField_restrict_opens
    (hD : IsContactDistribution I ∞ D) (hV : CMDiff ∞ (T% V)) (U : Opens M) :
    (fun y : U ↦ (contactVectorField I D V y : TangentSpace I y)) =
      contactVectorField I
        (fun y : U ↦ (D y).comap (mfderiv I I (Subtype.val : U → M) y).toLinearMap)
        (fun y : U ↦ (V y : TangentSpace I y)) := by
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  have hXs := contMDiff_contactVectorField hD hV
  refine (eq_contactVectorField_iff (hD.comap_mfderiv_subtypeVal (by simp) U)
    (contMDiff_restrict_opens hV U)
    ((contMDiff_restrict_opens hXs U).mdifferentiable (by simp))).2 ⟨?_, fun y ↦ ?_⟩
  · simpa only [Manifold.tangentSpaceOpenEquiv_symm_apply] using
      (preservesDistribution_contactVectorField hD hV).comap_mfderiv_subtypeVal (U := U)
        (hXs.of_le (by simp)).contMDiffOn
  · rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, Manifold.mfderiv_subtype_val_apply]
    exact contactVectorField_sub_mem hD hV y

/-- **The contact vector field of a section in a contact form on an open subset.** If `γ` is a
contact form on an open subset `U` whose kernel is the restriction of the smooth contact structure
`D`, then on `U` the contact vector field of `V` is the contact Hamiltonian vector field of
`γ(V)`, the function representing the section `[V]` in the trivialization of the contact line
given by `γ`. -/
theorem IsContactDistribution.contactVectorField_eq_contactHamiltonianVectorField_of_opens
    (hD : IsContactDistribution I ∞ D) (hV : CMDiff ∞ (T% V)) {U : Opens M}
    {γ : SmoothForm I U ℝ 1} (hγ : γ.IsContactForm)
    (hγD : ∀ y : U,
      γ.kerDistribution y = (D y).comap (mfderiv I I (Subtype.val : U → M) y).toLinearMap)
    (y : U) :
    contactVectorField I D V y =
      γ.contactHamiltonianVectorField (fun z ↦ γ.val z ![(V z : TangentSpace I z)]) y := by
  have h := congrFun (hD.contactVectorField_restrict_opens hV U) y
  rw [show (fun y : U ↦ (D y).comap (mfderiv I I (Subtype.val : U → M) y).toLinearMap) =
      γ.kerDistribution from (funext hγD).symm] at h
  exact h.trans
    (congrFun (hγ.contactVectorField_kerDistribution (contMDiff_restrict_opens hV U)) y)

/-! ### Local contact forms on open subsets -/

/-- Near every point, a smooth contact structure is the kernel of a contact form on an open
neighbourhood. -/
private theorem IsContactDistribution.exists_opens_isContactForm
    (hD : IsContactDistribution I ∞ D) (x₀ : M) :
    ∃ U : Opens M, x₀ ∈ U ∧ ∃ γ : SmoothForm I U ℝ 1, γ.IsContactForm ∧ ∀ y : U,
      γ.kerDistribution y = (D y).comap (mfderiv I I (Subtype.val : U → M) y).toLinearMap := by
  obtain ⟨W, hW, hx₀, α, hα⟩ := hD.exists_smoothForm_ker_eq_isContactFormAt x₀
  refine ⟨⟨W, hW⟩, hx₀, SmoothForm.mpullback Subtype.val contMDiff_subtypeVal α,
    SmoothForm.isContactForm_iff_forall_isContactFormAt.2 fun y ↦
      (SmoothForm.isContactFormAt_mpullback_subtype_val_iff α y).2 (hα y y.property).2,
    fun y ↦ ?_⟩
  rw [SmoothForm.kerDistribution_mpullback, SmoothForm.kerDistribution_eq_ker,
    (hα y y.property).1]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- On an open subset carrying a contact form `γ` with kernel `D`, a vector of `M` at a point of
the subset lies in `D` exactly when `γ` kills it. -/
private theorem mem_iff_of_opens {U : Opens M} {γ : SmoothForm I U ℝ 1}
    (hγD : ∀ y : U,
      γ.kerDistribution y = (D y).comap (mfderiv I I (Subtype.val : U → M) y).toLinearMap)
    (y : U) (w : TangentSpace I (y : M)) :
    w ∈ D y ↔ γ.val y ![(w : TangentSpace I y)] = 0 := by
  have h := SmoothForm.mem_kerDistribution (α := γ) (x := y) (v := (w : TangentSpace I y))
  rw [hγD y, Submodule.comap_mfderiv_subtype_val] at h
  exact h

/-! ### Time-dependent sections of the contact line -/

section TimeDependent

variable {V : ℝ → Π x : M, TangentSpace I x}
  (hV : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
    (fun p : ℝ × M ↦ (⟨p.2, V p.1 p.2⟩ : TangentBundle I M)))
include hV

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The slices of a jointly smooth time-dependent vector field are smooth. -/
private theorem contMDiff_slice (u : ℝ) : CMDiff ∞ (T% (V u)) :=
  hV.comp (contMDiff_const.prodMk contMDiff_id)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- A one-form on an open subset, evaluated on a jointly smooth time-dependent vector field, is a
jointly smooth function on the open subset. -/
private theorem contMDiff_apply_restrict {U : Opens M} (γ : SmoothForm I U ℝ 1) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (uncurry fun u (z : U) ↦ γ.val z ![(V u z : TangentSpace I z)]) := fun q ↦ by
  have hγ : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × U ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : U ↦ TangentSpace I y →L[ℝ] ℝ)
        q.2 (SmoothForm.degreeOneEquiv γ q.2)) q :=
    ((SmoothForm.degreeOneEquiv γ).contMDiff q.2).comp q contMDiffAt_snd
  exact (ContMDiffAt.clm_bundle_apply_scalar hγ
    (contMDiff_timeDependentField_opens (U := U) hV q)).congr_of_eventuallyEq
      (.of_forall fun m ↦ (SmoothForm.degreeOneEquiv_apply_apply_vec γ m.2 _).symm)

variable (hD : IsContactDistribution I ∞ D)
include hD

/-- On an open subset carrying a contact form `γ` with kernel `D`, the contact vector fields of a
time-dependent section are the contact Hamiltonian vector fields of its `γ`-components. -/
private theorem contactVectorField_eq_of_opens {U : Opens M} {γ : SmoothForm I U ℝ 1}
    (hγ : γ.IsContactForm)
    (hγD : ∀ y : U,
      γ.kerDistribution y = (D y).comap (mfderiv I I (Subtype.val : U → M) y).toLinearMap)
    (u : ℝ) :
    (fun y : U ↦ (contactVectorField I D (V u) y : TangentSpace I y)) =
      γ.contactHamiltonianVectorField fun z ↦ γ.val z ![(V u z : TangentSpace I z)] :=
  funext <| hD.contactVectorField_eq_contactHamiltonianVectorField_of_opens
    (contMDiff_slice hV u) hγ hγD

/-- The same identification at a point, with the tangent vector read in `M`. -/
private theorem contactVectorField_apply_eq_of_opens {U : Opens M} {γ : SmoothForm I U ℝ 1}
    (hγ : γ.IsContactForm)
    (hγD : ∀ y : U,
      γ.kerDistribution y = (D y).comap (mfderiv I I (Subtype.val : U → M) y).toLinearMap)
    (u : ℝ) (y : U) :
    contactVectorField I D (V u) y = mfderiv I I (Subtype.val : U → M) y
      (γ.contactHamiltonianVectorField (fun z ↦ γ.val z ![(V u z : TangentSpace I z)]) y) := by
  rw [Manifold.mfderiv_subtype_val_apply]
  exact congrFun (contactVectorField_eq_of_opens hV hD hγ hγD u) y

/-- **The contact vector fields of a time-dependent section are jointly smooth.** For a smooth
contact structure `D` and a jointly smooth time-dependent vector field `V`, the contact vector
fields `X_u` of the sections `[V_u]` of the contact line form a jointly smooth time-dependent
vector field. No contact form or coorientation of `D` is needed. -/
theorem IsContactDistribution.contMDiff_contactVectorField_uncurry :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦
        (⟨p.2, contactVectorField I D (V p.1) p.2⟩ : TangentBundle I M)) := by
  rintro ⟨u₀, x₀⟩
  obtain ⟨U, hx₀, γ, hγ, hγD⟩ := hD.exists_opens_isContactForm x₀
  -- On `ℝ × U` the field is the contact Hamiltonian field of the `γ`-components of `V`.
  have hloc := hγ.contMDiff_contactHamiltonianVectorField_uncurry (n := ∞) le_rfl
    (contMDiff_apply_restrict hV γ)
  let W : Opens (ℝ × M) := ⟨univ ×ˢ U, isOpen_univ.prod U.isOpen⟩
  let e : W → ℝ × U := fun q ↦ (q.val.1, ⟨q.val.2, q.property.2⟩)
  have he : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ e :=
    (contMDiff_fst.comp contMDiff_subtypeVal).prodMk
      ((ContMDiff.subtypeVal_comp_iff U _).1 (contMDiff_snd.comp contMDiff_subtypeVal))
  have heq : (fun q : W ↦
      (⟨q.val.2, contactVectorField I D (V q.val.1) q.val.2⟩ : TangentBundle I M)) =
      tangentMap I I (Subtype.val : U → M) ∘
        (fun q : ℝ × U ↦ (⟨q.2, γ.contactHamiltonianVectorField
          (fun z ↦ γ.val z ![(V q.1 z : TangentSpace I z)]) q.2⟩ : TangentBundle I U)) ∘
          e := by
    funext q
    simp only [Function.comp_apply, tangentMap, e]
    rw [contactVectorField_apply_eq_of_opens hV hD hγ hγD _ ⟨q.val.2, q.property.2⟩]
  refine contMDiffAt_subtype_iff (U := W) (x := ⟨(u₀, x₀), mem_univ _, hx₀⟩) |>.1 ?_
  rw [heq]
  exact (((contMDiff_subtypeVal (n := ω)).contMDiff_tangentMap le_top).contMDiffAt).comp _
    ((hloc _).comp _ he.contMDiffAt)

variable [I.Boundaryless]

/-- **The local step: the flow preserves `D` inside an open subset carrying a contact form.** If
the flow of the restriction of the contact vector fields `X_u` to an open subset `U`, on which `D`
is the kernel of a contact form, runs from `(s, z)` up to time `t`, then the differential of the
flow of `X_u` on `M` maps `D` at `z` into `D` at the image of `z`. -/
private theorem mfderiv_timeDependentFlowOf_mem_of_opens {U : Opens M} {γ : SmoothForm I U ℝ 1}
    (hγ : γ.IsContactForm)
    (hγD : ∀ y : U,
      γ.kerDistribution y = (D y).comap (mfderiv I I (Subtype.val : U → M) y).toLinearMap)
    {s t : ℝ} {z : U}
    (hz : ((s, t), z) ∈ timeDependentFlowDomain (I := I) (M := U)
      (fun u (y : U) ↦ contactVectorField I D (V u) y))
    {v : TangentSpace I (z : M)} (hv : v ∈ D z) :
    mfderiv I I (timeDependentFlowOf (fun u ↦ contactVectorField I D (V u)) s t) z v ∈
      D (timeDependentFlowOf (fun u ↦ contactVectorField I D (V u)) s t z) := by
  have hX₁ := (hD.contMDiff_contactVectorField_uncurry hV).of_le (m := 1) (by simp)
  obtain ⟨-, hφ⟩ := timeDependentFlowOf_restrict_opens hX₁ hz
  rw [mfderiv_timeDependentFlowOf_restrict_opens_apply hX₁ hz v, ← hφ]
  refine (mem_iff_of_opens hγD _ _).2 ?_
  -- On `U` the field is a contact Hamiltonian field of `γ`, whose flow rescales `γ`.
  have hZ : (fun u (y : U) ↦ contactVectorField I D (V u) y) =
      fun u ↦ γ.contactHamiltonianVectorField fun y ↦ γ.val y ![(V u y : TangentSpace I y)] :=
    funext (contactVectorField_eq_of_opens hV hD hγ hγD)
  rw [hZ] at hz ⊢
  have h0 : γ.val z ![(v : TangentSpace I z)] = 0 := (mem_iff_of_opens hγD z v).1 hv
  have h := (TauCeti.mpullback_apply_one _ γ.val z (v : TangentSpace I z)).symm.trans
    (congrArg (· ![(v : TangentSpace I z)])
      (hγ.mpullback_timeDependentFlowOf_contactHamiltonianVectorField
        ((contMDiff_apply_restrict hV γ).of_le (by simp)) hz))
  simp only [_root_.smul_apply, smul_eq_mul, h0, mul_zero] at h
  exact h

/-- **The flow of the contact vector fields of a time-dependent section preserves the contact
structure.** For a smooth contact structure `D` on a boundaryless manifold and a jointly smooth
time-dependent vector field `V`, wherever the flow `φ` of the contact vector fields `X_u` of the
sections `[V_u]` of the contact line runs from `(s, x)` up to time `t`, its differential maps the
hyperplane `D x` onto `D (φ_{s,t} x)`. No contact form, coorientation or compactness is needed. -/
theorem IsContactDistribution.map_mfderiv_timeDependentFlowOf_contactVectorField {s t : ℝ}
    {x : M} (h : ((s, t), x) ∈ timeDependentFlowDomain fun u ↦ contactVectorField I D (V u)) :
    (D x).map
        (mfderiv I I (timeDependentFlowOf (fun u ↦ contactVectorField I D (V u)) s t)
          x).toLinearMap =
      D (timeDependentFlowOf (fun u ↦ contactVectorField I D (V u)) s t x) := by
  have hX₁ := (hD.contMDiff_contactVectorField_uncurry hV).of_le (m := 1) (by simp)
  refine map_mfderiv_timeDependentFlowOf_eq_of_eventually (ξ := fun _ ↦ D) hX₁
    (fun u₀ y₀ ↦ ?_) h
  -- Near `y₀`, the flow is computed in an open set carrying a contact form.
  obtain ⟨U, hy₀, γ, hγ, hγD⟩ := hD.exists_opens_isContactForm y₀
  have hZ := contMDiff_timeDependentField_opens (U := U)
    (X := fun u ↦ contactVectorField I D (V u)) hX₁
  lift y₀ to U using hy₀
  have hdom : ∀ᶠ u in 𝓝 u₀, ((u₀, u), y₀) ∈ timeDependentFlowDomain (I := I) (M := U)
      (fun u (z : U) ↦ contactVectorField I D (V u) z) :=
    ((isOpen_timeDependentFlowDomain hZ).preimage
      (by fun_prop : Continuous fun u : ℝ ↦ ((u₀, u), y₀))).mem_nhds
      (mem_timeDependentFlowDomain_self hZ u₀ y₀)
  filter_upwards [hdom] with u hu
  have hφ := (timeDependentFlowOf_restrict_opens hX₁ hu).2
  obtain ⟨hback, hback'⟩ := timeDependentFlowOf_symm_of_mem hZ hu
  refine ⟨fun v hv ↦ mfderiv_timeDependentFlowOf_mem_of_opens hV hD hγ hγD hu hv,
    fun v hv ↦ ?_⟩
  -- Backward: flow from `u` to `u₀` from the image point, inside `U`.
  rw [← hφ] at hv ⊢
  have h' := mfderiv_timeDependentFlowOf_mem_of_opens hV hD hγ hγD hback hv
  rwa [← (timeDependentFlowOf_restrict_opens hX₁ hback).2, hback'] at h'

/-- **The time maps of the flow near a set of zeros.** For a smooth contact structure `D` on a
boundaryless manifold, a jointly smooth time-dependent vector field `V`, and a set `K` of points at
which every contact vector field `X_u` of `[V_u]` vanishes, the time map `φ_{s,t}` of the flow of
`X_u` is a smooth partial diffeomorphism whose source and target are open neighbourhoods of `K`,
which fixes every point of `K` and whose differential maps `D` onto `D` at every point of its
source. Neither `K` nor `M` need be compact. -/
theorem IsContactDistribution.exists_partialDiffeomorph_map_mfderiv_eq_of_contactVectorField_eq_zero
    {K : Set M} (hK : ∀ p ∈ K, ∀ u, contactVectorField I D (V u) p = 0) (s t : ℝ) :
    ∃ φ : PartialDiffeomorph I I M M ∞,
      ⇑φ = timeDependentFlowOf (fun u ↦ contactVectorField I D (V u)) s t ∧
      K ⊆ φ.source ∧ K ⊆ φ.target ∧ (∀ p ∈ K, φ p = p) ∧
      ∀ x ∈ φ.source, (D x).map (mfderiv I I φ x).toLinearMap = D (φ x) := by
  have hX := hD.contMDiff_contactVectorField_uncurry hV
  have hφ : ⇑(timeDependentFlowPartialDiffeomorph le_top hX s t) =
      timeDependentFlowOf (fun u ↦ contactVectorField I D (V u)) s t :=
    funext (timeDependentFlowPartialDiffeomorph_apply le_top hX s t)
  refine ⟨timeDependentFlowPartialDiffeomorph le_top hX s t, hφ,
    fun p hp ↦ (mem_timeDependentFlowPartialDiffeomorph_source_iff le_top hX).2
      (mem_timeDependentFlowDomain_of_forall_eq_zero (hK p hp) s t),
    fun p hp ↦ (mem_timeDependentFlowPartialDiffeomorph_target_iff le_top hX).2
      (mem_timeDependentFlowDomain_of_forall_eq_zero (hK p hp) t s),
    fun p hp ↦ hφ ▸ timeDependentFlowOf_eq_self_of_forall_eq_zero (hX.of_le (by simp))
      (hK p hp) s t,
    fun x hx ↦ ?_⟩
  rw [hφ]
  exact hD.map_mfderiv_timeDependentFlowOf_contactVectorField hV
    ((mem_timeDependentFlowPartialDiffeomorph_source_iff le_top hX).1 hx)

/-! ### Second-order zeros of a section, read in a local contact form -/

section Zero

variable {U : Opens M} {γ : SmoothForm I U ℝ 1} (hγ : γ.IsContactForm)
  (hγD : ∀ y : U,
    γ.kerDistribution y = (D y).comap (mfderiv I I (Subtype.val : U → M) y).toLinearMap)
  {p : U} (hp : ∀ u, γ.val p ![(V u p : TangentSpace I p)] = 0 ∧
    mvfderiv I (fun z : U ↦ γ.val z ![(V u z : TangentSpace I z)]) p = 0)
include hγ hγD hp

omit [I.Boundaryless] in
/-- **The contact vector fields vanish at a second-order zero of a section.** If, in a contact form
`γ` on an open subset defining `D`, the `γ`-components of all the sections `[V_u]` vanish together
with their differentials at `p`, then every contact vector field `X_u` vanishes at `p`. -/
theorem IsContactDistribution.contactVectorField_eq_zero_of_jet_eq_zero (u : ℝ) :
    contactVectorField I D (V u) p = 0 := by
  rw [contactVectorField_apply_eq_of_opens hV hD hγ hγD,
    γ.contactHamiltonianVectorField_eq_zero_of_jet_eq_zero (hp u).1 (hp u).2, map_zero]

/-- The differential of the flow at a second-order zero is that of the flow of the contact
Hamiltonian fields of the `γ`-components, computed in the open subset. -/
private theorem mfderiv_timeDependentFlowOf_apply_eq_of_opens (s t : ℝ) (v : E) :
    mfderiv I I (timeDependentFlowOf (fun u ↦ contactVectorField I D (V u)) s t) p v =
      mfderiv I I (timeDependentFlowOf (fun u ↦ γ.contactHamiltonianVectorField
        fun z ↦ γ.val z ![(V u z : TangentSpace I z)]) s t) p v := by
  have hX₁ := (hD.contMDiff_contactVectorField_uncurry hV).of_le (m := 1) (by simp)
  rw [mfderiv_timeDependentFlowOf_restrict_opens_apply hX₁
    (mem_timeDependentFlowDomain_of_forall_eq_zero
      (X := fun u (z : U) ↦ contactVectorField I D (V u) z)
      (hD.contactVectorField_eq_zero_of_jet_eq_zero hV hγ hγD hp) s t) v]
  exact congrArg (fun Y ↦ mfderiv I I (timeDependentFlowOf Y s t) p v)
    (funext (contactVectorField_eq_of_opens hV hD hγ hγD))

/-- **At a second-order zero the flow induces the identity on the contact line.** If, in a contact
form `γ` on an open subset defining `D`, the `γ`-components of the sections `[V_u]` vanish
together with their differentials at `p`, then the flow `φ` of the contact vector fields fixes `p`
(`TauCeti.IsContactDistribution.contactVectorField_eq_zero_of_jet_eq_zero`), and its differential
at `p` preserves `γ_p`: `γ_p(dφ_{s,t}(p) v) = γ_p(v)`. -/
theorem IsContactDistribution.apply_mfderiv_timeDependentFlowOf_contactVectorField_of_opens
    (s t : ℝ) (v : E) :
    γ.val p ![(mfderiv I I (timeDependentFlowOf (fun u ↦ contactVectorField I D (V u)) s t) p v :
      TangentSpace I p)] = γ.val p ![(v : TangentSpace I p)] := by
  rw [mfderiv_timeDependentFlowOf_apply_eq_of_opens hV hD hγ hγD hp]
  exact hγ.apply_mfderiv_timeDependentFlowOf_contactHamiltonianVectorField
    ((contMDiff_apply_restrict hV γ).of_le (by simp)) hp s t v

/-- **The variational equation of the flow at a second-order zero of a section.** If, in a contact
form `γ` on an open subset defining `D`, the `γ`-components `G_u` of the sections `[V_u]` vanish
together with their differentials at `p`, then the differentials `A(u) = dφ_{s,u}(p)` of the flow
of the contact vector fields have derivative `B` at time `t` exactly when every `B w` lies in the
contact hyperplane and `dγ_p(B w, v) = -Hess G_t (p) (A(t) w, v)` for every `v` in it. So `A`
solves `A' = L_t A` for the linearization `L_t`, determined by the Hessian of `G_t` at `p` through
the Levi form `dγ_p`. -/
theorem IsContactDistribution.hasDerivAt_mfderiv_timeDependentFlowOf_contactVectorField_iff_of_opens
    (s t : ℝ) (B : E →L[ℝ] E) :
    HasDerivAt (fun u ↦ (mfderiv I I
        (timeDependentFlowOf (fun u ↦ contactVectorField I D (V u)) s u) p : E →L[ℝ] E))
        B t ↔
      ∀ w, B w ∈ γ.kerDistribution p ∧
        ∀ v ∈ γ.kerDistribution p, mextDeriv γ.val p ![B w, v] =
        -criticalHessian I (fun z : U ↦ γ.val z ![(V t z : TangentSpace I z)]) p
          (mfderiv I I (timeDependentFlowOf (fun u ↦ contactVectorField I D (V u)) s t) p w)
            v := by
  have heq (u : ℝ) : (mfderiv I I
      (timeDependentFlowOf (fun u ↦ contactVectorField I D (V u)) s u) p : E →L[ℝ] E) =
      mfderiv I I (timeDependentFlowOf (fun u ↦ γ.contactHamiltonianVectorField
        fun z ↦ γ.val z ![(V u z : TangentSpace I z)]) s u) p :=
    ContinuousLinearMap.ext (mfderiv_timeDependentFlowOf_apply_eq_of_opens hV hD hγ hγD hp s u)
  simp only [heq]
  exact hγ.hasDerivAt_mfderiv_timeDependentFlowOf_contactHamiltonianVectorField_iff
    ((contMDiff_apply_restrict hV γ).of_le (by simp)) hp s t B

end Zero

end TimeDependent

end TauCeti
