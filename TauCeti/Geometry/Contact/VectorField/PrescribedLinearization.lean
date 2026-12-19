/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.VectorField.PrescribedHessian
public import TauCeti.Geometry.Contact.VectorField.TimeDependent
import TauCeti.Analysis.ODE.Caratheodory
import TauCeti.Geometry.Contact.Pullback
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Contact flows of a contact structure with a prescribed linearization along a submanifold

Let `D` be a smooth contact structure on a Hausdorff, second countable, finite-dimensional
manifold `M` without boundary, given by its hyperplanes alone, so that its contact line `TM ⧸ D`
may be nontrivial and `D` need not be the kernel of any global one-form. Let `i : Q → M` be a
closed embedding which is isotropic, `d i (T Q) ⊆ D`. Along the image prescribe a time-dependent
family of endomorphisms `L u q` of `T_{i q} M`, jointly smooth in `(u, q)` in tangent coordinates,
with values in the Levi orthogonal of the tangent image of `i` (`TauCeti.leviOrthogonal`) and
symmetric for the Levi form on `D (i q)`: `L_D(L a, b) = L_D(L b, a)`, that is, infinitesimally
symplectic on `D (i q)`.

This file realizes any such family by a contactomorphism germ of `D`
(`TauCeti.IsContactDistribution.exists_partialDiffeomorph_map_mfderiv_eq_mfderiv_eq`): for all
times `s` and `t` there is a partial diffeomorphism `φ` whose source and target are open
neighbourhoods of `i(Q)`, which fixes `i(Q)` pointwise, whose differential carries `D` onto `D` at
every point of its source, which induces the identity on the contact line at each point `i q`,
and whose differential at `i q` is `A(t)` for the solution `A` of the linear equation
`A' = L(u, q) A` with `A(s) = 1`. Neither `Q` nor `M` need be compact, and no contact form or
coorientation is chosen. This is the version for contact structures of the construction for
contact forms
(`TauCeti.SmoothForm.IsContactForm.exists_partialDiffeomorph_mpullback_eq_smul_mfderiv_eq`).

**Construction.** A section of the contact line is the class of a vector field `V`, and its
contact vector field `X_V` (`TauCeti.contactVectorField`) is read in any local contact form `γ`
defining `D` as the contact Hamiltonian vector field of `γ(V)`. There is a jointly smooth
time-dependent vector field `V`, vanishing along `i(Q)`, whose components `α(V_u)` in every local
defining form `α` have a critical point at `i q` with critical Hessian `-dα(L u q ·, ·)` on
`T_{i q} M × D (i q)`
(`TauCeti.IsContactDistribution.exists_contMDiff_criticalHessian_apply_eq_neg_mextDeriv`). This is
the line-valued quadratic Hamiltonian of the isotropic neighbourhood theorem: over a contact line
which is nontrivial along `i(Q)` it cannot be read in a single contact form. The contact vector
fields of `V_u` vanish along `i(Q)`, so the time maps of their flow are partial diffeomorphisms
fixing `i(Q)` and preserving `D`
(`exists_partialDiffeomorph_map_mfderiv_eq_of_contactVectorField_eq_zero`, in the namespace
`TauCeti.IsContactDistribution`).
Near `i q`, `D` is the kernel of a one-form `α` on `M` which is a contact form there
(`TauCeti.IsContactDistribution.exists_smoothForm_ker_eq_isContactFormAt`); on that open set its
restriction `γ` is a contact form with the critical Hessians above, through the second-order chain
rule (`TauCeti.criticalHessian_comp_apply`). There the differentials `dφ_{s,u}(i q)` preserve
`γ_{i q}` (`apply_mfderiv_timeDependentFlowOf_contactVectorField_of_opens`), so they induce the
identity on the contact line, and they solve the variational equation whose velocity is
determined by the Hessian of `γ(V_u)`
(`hasDerivAt_mfderiv_timeDependentFlowOf_contactVectorField_iff_of_opens`, both in the namespace
`TauCeti.IsContactDistribution`).
For these Hessians the velocity is `L u q`, and uniqueness of solutions of linear equations
identifies the differentials with `A`.

This is the correcting flow of the isotropic neighbourhood theorem for contact structures with a
possibly nontrivial contact line: there `L` is the generator of the path of conformal symplectic
normal maps induced by a first contactomorphism germ, and the flow undoes that path, so that the
composite realizes a prescribed conformal symplectic normal map exactly.

## Main results

* `TauCeti.IsContactDistribution.exists_partialDiffeomorph_map_mfderiv_eq_mfderiv_eq`: a
  contactomorphism germ of a contact structure fixing a closed isotropic submanifold and inducing
  the identity on its contact line there, with differential along it the solution of a
  prescribed linear equation.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 2.5 (the isotropic neighbourhood theorem, Theorem 2.5.8, and its proof).
* A. Weinstein, *Neighborhood classification of isotropic embeddings*, Journal of Differential
  Geometry 16 (1981), 125–128.
-/

public section

noncomputable section

open Bundle Filter Function Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {D : Π x : M, Submodule ℝ (TangentSpace I x)}

/-- **A local contact form carrying the prescribed Hessians.** Let `V` be a jointly smooth
time-dependent vector field vanishing at `x`, such that for every one-form `α` on `M` with kernel
`D` near `x` the functions `α(V_u)` have a critical point at `x` with critical Hessian
`-dα(L u ·, ·)` on `T_x M × D x`. Then `x` has an open neighbourhood `U` carrying a contact form
`γ` with kernel `D`, in which the same holds for the functions `γ(V_u)` on `U`, with `D x` read as
the kernel of `γ` at `x`. -/
private theorem exists_opens_isContactForm_criticalHessian (hD : IsContactDistribution I ∞ D)
    {V : ℝ → Π x : M, TangentSpace I x}
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, V p.1 p.2⟩ : TangentBundle I M)))
    {x : M} (hV0 : ∀ u, V u x = 0) {L : ℝ → TangentSpace I x →L[ℝ] TangentSpace I x}
    (hVH : ∀ u (α : SmoothForm I M ℝ 1), (∀ᶠ z in 𝓝 x, RoughForm.ker α.val z = D z) →
      mvfderiv I (fun y ↦ α.val y ![V u y]) x = 0 ∧
        ∀ v, ∀ w ∈ D x, criticalHessian I (fun y ↦ α.val y ![V u y]) x v w =
          -mextDeriv α.val x ![L u v, w]) :
    ∃ U : Opens M, ∃ hx : x ∈ U, ∃ γ : SmoothForm I U ℝ 1, γ.IsContactForm ∧
      (∀ y : U,
        γ.kerDistribution y = (D y).comap (mfderiv I I (Subtype.val : U → M) y).toLinearMap) ∧
      (∀ u, γ.val ⟨x, hx⟩ ![(V u x : TangentSpace I (⟨x, hx⟩ : U))] = 0 ∧
        mvfderiv I (fun z : U ↦ γ.val z ![(V u z : TangentSpace I z)]) ⟨x, hx⟩ = 0) ∧
      ∀ u v, ∀ w ∈ γ.kerDistribution ⟨x, hx⟩,
        mextDeriv γ.val ⟨x, hx⟩ ![L u v, w] =
          -criticalHessian I (fun z : U ↦ γ.val z ![(V u z : TangentSpace I z)]) ⟨x, hx⟩ v w := by
  obtain ⟨W, hW, hxW, α, hα⟩ := hD.exists_smoothForm_ker_eq_isContactFormAt x
  set U : Opens M := ⟨W, hW⟩
  set γ := SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal α
  have hγD (y : U) :
      γ.kerDistribution y = (D y).comap (mfderiv I I (Subtype.val : U → M) y).toLinearMap := by
    rw [SmoothForm.kerDistribution_mpullback, SmoothForm.kerDistribution_eq_ker,
      (hα y y.property).1]
  have hker (y : U) : γ.kerDistribution y = D y := by
    rw [hγD]
    ext v
    simp only [Submodule.mem_comap, ContinuousLinearMap.coe_coe,
      Manifold.mfderiv_subtype_val_apply]
    -- The two sides differ only in reading `v` in `T_y U` or in `T_y M`, both the model space.
    exact Iff.rfl
  -- On `U` the functions `γ(V_u)` are the restrictions of the functions `α(V_u)` on `M`.
  have hfun (u : ℝ) : (fun z : U ↦ γ.val z ![(V u z : TangentSpace I z)]) =
      (fun y ↦ α.val y ![V u y]) ∘ Subtype.val :=
    funext fun z ↦ by
      rw [comp_apply, SmoothForm.coe_mpullback_subtype_val_apply]
      -- The vector `V u z` is read in `T_z U` on one side and in `T_z M` on the other.
      exact rfl
  have hαx (u : ℝ) := hVH u α (eventually_of_mem (hW.mem_nhds hxW) fun z hz ↦ (hα z hz).1)
  refine ⟨U, hxW, γ, SmoothForm.isContactForm_iff_forall_isContactFormAt.2 fun y ↦
      (SmoothForm.isContactFormAt_mpullback_subtype_val_iff α y).2 (hα y y.property).2,
    hγD, fun u ↦ ⟨?_, ?_⟩, fun u v w hw ↦ ?_⟩
  · exact (SmoothForm.degreeOneEquiv_apply_apply_vec γ ⟨x, hxW⟩ (V u x)).symm.trans
      (by rw [hV0 u]; exact map_zero _)
  · rw [hfun, Manifold.mvfderiv_comp_subtype_val]
    exact (hαx u).1
  -- The second-order chain rule along the inclusion, at the critical point `x`.
  have hf : ContMDiff I 𝓘(ℝ) ∞ fun y ↦ α.val y ![V u y] :=
    α.contMDiff_apply_vectorField (hV.comp (contMDiff_const.prodMk contMDiff_id))
  have h := criticalHessian_comp_apply (φ := Subtype.val) (y := (⟨x, hxW⟩ : U)) rfl
    ((hf x).of_le (by simp)) contMDiff_subtypeVal.contMDiffAt (mem_criticalPoints.2 (hαx u).1) v w
  -- The differential of the inclusion of `U` fixes the tangent vectors at `x`.
  have hv (a : TangentSpace I x) : mfderiv I I (Subtype.val : U → M) ⟨x, hxW⟩ a = a :=
    Manifold.mfderiv_subtype_val_apply _ a
  have hw' (a : TangentSpace I (⟨x, hxW⟩ : U)) :
      mfderiv I I (Subtype.val : U → M) ⟨x, hxW⟩ a = a :=
    Manifold.mfderiv_subtype_val_apply _ a
  have hwD : w ∈ D x := by
    rw [hker] at hw
    exact hw
  rw [hv, hw', (hαx u).2 v w hwD] at h
  rw [hfun]
  refine Eq.trans ?_ (congrArg Neg.neg h).symm
  rw [neg_neg]
  exact (SmoothForm.mextDeriv_mpullback_apply_two Subtype.val contMDiff_subtypeVal α ⟨x, hxW⟩
    (L u v) w).trans (by rw [hv, hw'])

variable {E' H' Q : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [TopologicalSpace Q]
  [ChartedSpace H' Q] [IsManifold J ∞ Q]

/-- **A contactomorphism germ of a contact structure with prescribed linearization along a closed
isotropic submanifold.** Let `D` be a smooth contact structure on a Hausdorff, second countable,
finite-dimensional manifold without boundary, given by its hyperplanes alone, and `i : Q → M` an
isotropic embedding with closed image of a finite-dimensional boundaryless manifold. Let `L u q`
be endomorphisms of `T_{i q} M`, jointly smooth in `(u, q)` in tangent coordinates, with values in
the Levi orthogonal of the tangent image of `i` and symmetric for the Levi form on `D (i q)`. Then
for all times `s` and `t` there is a partial diffeomorphism `φ` of `M` whose source and target
contain `i(Q)`, which fixes `i(Q)` pointwise, whose differential maps `D` onto `D` at every point of
its source, which induces the identity on the contact line `T_{i q} M ⧸ D (i q)`, and whose
differential at `i q` is `A(t)` for every solution `A` of `A' = L(u, q) A` with `A(s) = 1`. No
contact form, coorientation or compactness is needed: the contact line may be nontrivial along
`i(Q)`. -/
theorem IsContactDistribution.exists_partialDiffeomorph_map_mfderiv_eq_mfderiv_eq
    [SecondCountableTopology M] (hD : IsContactDistribution I ∞ D) (i : SmoothEmbedding J I ∞ Q M)
    (hi : IsClosed (range i)) (hiD : IsHorizontalMap J D i)
    (L : ℝ → (q : Q) → TangentSpace I (i q) →L[ℝ] TangentSpace I (i q))
    (hL : ∀ p₀ : ℝ × Q, ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTangentCoordinates I I (fun p : ℝ × Q ↦ i p.2) (fun p ↦ i p.2)
        (fun p ↦ L p.1 p.2) p₀) p₀)
    (hLD : ∀ u q v, L u q v ∈ leviOrthogonal J D i q)
    (hLsymm : ∀ u q (a b : D (i q)),
      distributionLeviForm D (i q) ⟨L u q a, leviOrthogonal_le (hLD u q a)⟩ b =
        distributionLeviForm D (i q) ⟨L u q b, leviOrthogonal_le (hLD u q b)⟩ a)
    (s t : ℝ) :
    ∃ φ : PartialDiffeomorph I I M M ∞, range i ⊆ φ.source ∧ range i ⊆ φ.target ∧
      (∀ q, φ (i q) = i q) ∧
      (∀ x ∈ φ.source, (D x).map (mfderiv I I φ x).toLinearMap = D (φ x)) ∧
      (∀ q v, (D (i q)).mkQ (mfderiv I I φ (i q) v) = (D (i q)).mkQ v) ∧
      ∀ q (A : ℝ → E →L[ℝ] E), (∀ u, HasDerivAt A ((L u q : E →L[ℝ] E).comp (A u)) u) →
        A s = 1 → mfderiv I I φ (i q) = A t := by
  obtain ⟨V, hV, hV0, hVH⟩ :=
    hD.exists_contMDiff_criticalHessian_apply_eq_neg_mextDeriv (IT := 𝓘(ℝ, ℝ)) i hi hiD L hL hLD
      hLsymm
  have hLD' (u : ℝ) (q : Q) (v : TangentSpace I (i q)) : L u q v ∈ D (i q) :=
    leviOrthogonal_le (hLD u q v)
  choose U hU γ hγ hγD hp hH using fun q ↦
    exists_opens_isContactForm_criticalHessian hD hV (hV0 · q) (hVH · q)
  have hK : ∀ x ∈ range i, ∀ u, contactVectorField I D (V u) x = 0 := by
    rintro _ ⟨q, rfl⟩ u
    exact hD.contactVectorField_eq_zero_of_jet_eq_zero
      (hV.comp (contMDiff_const.prodMk contMDiff_id)) (hγ q) (hγD q) (hp q u).1 (hp q u).2
  obtain ⟨φ, hφ, hsrc, htgt, hfix, hmap⟩ :=
    hD.exists_partialDiffeomorph_map_mfderiv_eq_of_contactVectorField_eq_zero hV hK s t
  refine ⟨φ, hsrc, htgt, fun q ↦ hfix _ (mem_range_self q), hmap, fun q v ↦ ?_,
    fun q A hA hAs ↦ ?_⟩
  · -- In the local contact form `γ` near `i q`, the differential of the flow preserves `γ_{i q}`.
    refine (Submodule.Quotient.eq (D (i q))).2
      ((SmoothForm.mem_iff_apply_eq_zero_of_kerDistribution_eq_comap (hγD q) ⟨i q, hU q⟩ _).2 ?_)
    -- A one-form is linear in its argument; the tangent spaces of `U` at `i q` and of `M` there
    -- are both the model space `E`.
    refine (ContinuousAlternatingMap.map_vecCons_sub _ _ _ ![]).trans (sub_eq_zero.2 ?_)
    rw [hφ]
    exact hD.apply_mfderiv_timeDependentFlowOf_contactVectorField_of_opens hV (hγ q) (hγD q)
      (hp q) s t v
  -- The differentials of the flow at `i q` solve `A' = L A`: the velocity characterized by the
  -- Hessian `-dγ(L ·, ·)` is `L`.
  set Af : ℝ → E →L[ℝ] E := fun u ↦ mfderiv I I
    (timeDependentFlowOf (fun u ↦ contactVectorField I D (V u)) s u) (i q)
  have hd (u : ℝ) : HasDerivAt Af ((L u q : E →L[ℝ] E).comp (Af u)) u :=
    (hD.hasDerivAt_mfderiv_timeDependentFlowOf_contactVectorField_iff_of_opens hV (hγ q) (hγD q)
      (hp q) s u _).2 fun w ↦
        ⟨SmoothForm.mem_kerDistribution.2
          ((SmoothForm.mem_iff_apply_eq_zero_of_kerDistribution_eq_comap (hγD q) ⟨i q, hU q⟩
            _).1 (hLD' u q _)), fun v hv ↦ hH q u _ v hv⟩
  -- `L u q` is continuous in `u`: at points with the same `q`, reading in the tangent coordinates
  -- of `(u₀, q)` changes nothing.
  have hLc : Continuous fun u ↦ (L u q : E →L[ℝ] E) := continuous_iff_continuousAt.2 fun u₀ ↦
    ((hL (u₀, q)).continuousAt.comp (f := fun u : ℝ ↦ (u, q))
      (continuous_id.prodMk continuous_const).continuousAt).congr
      (Eventually.of_forall fun u ↦
        TauCeti.Manifold.inTangentCoordinates_eq_self_of_eq _ _ _ rfl rfl)
  -- Both solve the same linear equation with value `1` at time `s`.
  have hAeq := ((ContinuousLinearMap.compL ℝ E E E).continuous.comp hLc).eq_of_hasDerivAt_clm_apply
    (t₀ := s) hd hA (by
      rw [hAs]
      simp only [Af, mfderiv_timeDependentFlowOf_self]
      exact ContinuousLinearMap.one_def.symm)
  rw [hφ]
  exact congrFun hAeq t

end TauCeti
