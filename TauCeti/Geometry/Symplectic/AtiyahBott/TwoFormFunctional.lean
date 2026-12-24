/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.AtiyahBott.DeformationCohomology
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Manifold.ContMDiff.Parametrization
import TauCeti.Geometry.Manifold.DeRham.Integration.Localization
import TauCeti.Geometry.Manifold.DifferentialForm.Poincare
import TauCeti.Geometry.Manifold.FiberBundle.Principal.AdPairing.LocalFrame
import TauCeti.Geometry.Manifold.FiberBundle.Principal.AdPairing.Nondegenerate
import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Parallel.Frame

/-!
# Functionals on tensorial two-forms and primitives of `d_A`-closed one-forms

Let `P → Σ` be a smooth principal `G`-bundle over a closed oriented surface, `κ` a symmetric
nondegenerate bilinear form on the Lie algebra `𝔤` invariant under the adjoint action, and `A` a
connection form whose curvature `F_A` takes values fixed by the adjoint action of `G`: a flat
connection, or a connection of constant central curvature `F_A = X ⊗ vol_Σ` with `X` fixed by the
adjoint action. Integration by parts gives `∫_Σ κ(d_A b, ξ) = -Ω(d_A ξ, b)` for a section `ξ` of
`ad P` and a tensorial one-form `b`, where `Ω(a, b) = ∫_Σ κ(a ∧ b)` is the Atiyah–Bott form. So the
functional `λ(c) = ∫_Σ κ(c, ξ)` on the tensorial two-forms has `λ(d_A b) = -Ω(a, b)` with
`a = d_A ξ`. This file proves the converse
(`TauCeti.PrincipalBundle.exists_adCovariantDeriv_eq_forall_apply_eq`): if `d_A a = 0`, then every
linear functional `λ` with `λ(d_A b) = -Ω(a, b)` for all `b` is `c ↦ ∫_Σ κ(c, ξ)` for a section `ξ`
with `d_A ξ = a`.

It contains Poincaré duality for the flat local system `ad P` in two degrees. For `a = 0` the
functionals are those on `H²_A(Σ; ad P)`, and `ξ` is parallel. If `Ω(a, ·)` vanishes on `ker d_A`,
it factors through `d_A`, so such a `λ` exists, and `a` is `d_A`-exact.

The proof is local, and uses neither elliptic theory nor continuity of `λ`.

* **Local primitives.** In a local parallel frame `v ↦ ζ_v` of `ad P`
  (`TauCeti.PrincipalBundle.IsConnectionForm.exists_parallelFrame_of_forall_adjoint`), `a` is a
  combination of frame sections with closed real one-forms as coefficients, so near any point
  `a = d_A η` for a section `η`
  (`TauCeti.PrincipalBundle.exists_eventually_adCovariantDeriv_val_eq`).
* **Local form of the functional.** Over a disc where `a = d_A η`, the functional
  `λ(c) - ∫_Σ κ(c, η)` kills `(π^* f) ζ_v` for every real two-form `f` supported in the disc with
  `∫_Σ f = 0`, since `f = db` with `b` supported in the disc
  (`TauCeti.exists_mextDeriv_eq_of_tsupport_subset_of_integralTopForm_eq_zero`). So on such products
  it is `∫_Σ κ(·, ζ_w)` for a vector `w` of the Lie algebra
  (`TauCeti.PrincipalBundle.exists_forall_apply_baseFormSMul_eq`), and `λ` is
  `∫_Σ κ(·, η + ζ_w)`.
* **Gluing.** A partition of unity combines the local sections `η + ζ_w` into a section `ξ`
  representing `λ` on every tensorial two-form
  (`TauCeti.PrincipalBundle.apply_eq_integralTopFormₗ_adPairing`). Then `Ω(d_A ξ - a, b) = 0` for
  every `b`, and `d_A ξ = a` as `Ω` is nondegenerate on the tensorial one-forms.

## Main results

* `TauCeti.PrincipalBundle.exists_eventually_adCovariantDeriv_val_eq`: a tensorial one-form `a`
  with `d_A a = 0` is locally `d_A η` for a section `η` of `ad P`, the local exactness of the
  twisted de Rham complex in degree one.
* `TauCeti.PrincipalBundle.exists_adCovariantDeriv_eq_forall_apply_eq`: a functional `λ` on the
  tensorial two-forms with `λ(d_A b) = -Ω(a, b)`, for `a` with `d_A a = 0`, is integration against
  a section `ξ` with `d_A ξ = a`.

## References

* J. Huebschmann, *Symplectic and Poisson structures of certain moduli spaces*, Duke Math. J. 80
  (1995), §1.2 (the pairings on the cohomology of the deformation complex of a flat connection).
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, §§5 and 7 (Poincaré
  duality, and cohomology with values in a flat bundle).
-/

public section

noncomputable section

open Bundle Function Manifold Module Set Filter
open scoped ContDiff Manifold Topology
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]
  [IB.Boundaryless] [IG.Boundaryless] [FiniteDimensional ℝ EB] [CompactSpace B] [T2Space B]
  [FiniteDimensional ℝ EG]
  {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
  (o : Manifold.Orientation IB B (Fin 2))
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

include hκ in
omit [CompactSpace B] in
/-- **Local primitives for the covariant derivative.** Let the curvature of `A` take values fixed
by the adjoint action. A tensorial one-form `a` with `d_A a = 0` is `d_A η` over a neighbourhood of
any point of the base, for a section `η` of `ad P`. In a parallel frame `ζ_v` near the point,
`a = Σ_j (π^* α_j) ζ_{e_j}` for the real one-forms `α_j = κ(a, ζ_{e'_j})`, where `e'` is the
`κ`-dual basis of `e`. They are closed near the point, and `η = Σ_j (π^* h_j) ζ_{e_j}` for local
primitives `h_j`. -/
theorem exists_eventually_adCovariantDeriv_val_eq (hκs : ∀ u v, κ u v = κ v u)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A)
    (hF : ∀ (g : G) x v, Lie.adjointContinuousLinearMap (I := IG) g
      ((gaugeCurvature β A).val x v) = (gaugeCurvature β A).val x v)
    {a : adTensorialForms G P IB IG 1} (ha : a ∈ LinearMap.ker (adCovariantExtDeriv hβ hA))
    (b₀ : B) :
    ∃ η : adTensorialForms G P IB IG 0, ∀ᶠ b in 𝓝 b₀, ∀ x, proj G P x = b →
      (adCovariantDeriv hβ hA η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1).val x =
        (a : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1).val x := by
  obtain ⟨U, hU, hbU, -, Z, hframe, hpar⟩ :=
    hA.exists_parallelFrame_of_forall_adjoint hβ hF (b₀ := b₀) univ_mem
  have hN : κ.toBilinForm.Nondegenerate := .ofSeparatingLeft hκ'
  set e := Module.finBasis ℝ EG
  set e' := κ.toBilinForm.dualBasis hN e with he'
  -- The coefficients `α_j` are closed over `U`, since the frame is parallel there.
  let α (j) : SmoothForm IB B ℝ 1 := adPairing κ hκ a (Z (e' j))
  have hα (j) (b : B) (hb : b ∈ U) : mextDeriv (α j).val b = 0 := by
    have h := adPairing_adCovariantExtDeriv hβ hκ hκs hA a (Z (e' j))
    rw [LinearMap.mem_ker.1 ha, map_zero, LinearMap.zero_apply] at h
    have h0 : (adPairing κ hκ (-adCovariantDeriv hβ hA (Z (e' j))) a).val b = 0 :=
      adPairing_val_eq_zero fun x hx ↦ .inl (by
        rw [Submodule.coe_neg, Submodule.coe_neg, Pi.neg_apply, coe_adCovariantDeriv,
          hpar (e' j) x (hx ▸ hb), neg_zero])
    rw [← mextDerivₗ_apply]
    exact ((congrFun (congrArg Subtype.val h) b).trans
      ((congrArg (_ + ·) h0).trans (add_zero _))).symm
  -- Local primitives `h_j` of the `α_j`.
  choose V hV ψ hψ hdψ using fun j ↦ exists_mextDeriv_eq_nhds (I := IB) (r := ⊤) le_top
    (α j).isSmoothForm (x := b₀) (Filter.mem_of_superset (hU.mem_nhds hbU) (hα j))
  let h (j) : SmoothForm IB B ℝ 0 := ⟨ψ j, (hψ j).mem_smoothBundleForms⟩
  refine ⟨∑ j, baseFormSMul (h j) (Z (e j)), ?_⟩
  filter_upwards [hU.mem_nhds hbU, Filter.iInter_mem.2 hV] with b hb hbV x hx
  subst hx
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  -- The value of a sum of forms is the sum of the values.
  rw [map_sum, Submodule.coe_sum, Submodule.coe_sum, Finset.sum_apply, _root_.sum_apply]
  obtain ⟨g, hg⟩ := hframe x hb
  refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    (Lie.sum_apply_adjointContinuousLinearMap_dualBasis_smul_eq hκ hκs hN e g
      ((a : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1).val x v))
  -- `d_A ((π^* h_j) ζ_{e_j}) = (π^* α_j) ζ_{e_j}` at `x`.
  refine ((congrArg (fun θ ↦ θ.val x v) (coe_adCovariantDeriv hβ hA _)).trans
    (gaugeCovariantDeriv_baseFormSMul_apply (h j) (Z (e j)) (hpar (e j) x hb) v)).trans ?_
  rw [baseFormSMul_apply, mextDerivₗ_apply, hdψ j _ (mem_iInter.1 hbV j), hg]
  refine congrArg (· • _) ?_
  refine ((adPairing_apply_mfderiv (k := 1) (l := 0) (hκ := hκ) (η := a) (η' := Z (e' j)) x
    v).trans (SmoothForm.wedgeWith_apply_zero_right _ _ _ x v)).trans ?_
  rw [hg, he']
  -- The two sides differ only in the types read through `adPairing_apply_mfderiv`: its tangent
  -- vectors are indexed by `Fin (1 + 0)` and its value lies in the fibre
  -- `Bundle.Trivial B ℝ (π x)`, which are `Fin 1` and `ℝ` by definition.
  rfl

/-- **The local form of a functional with a prescribed boundary term.** Let the curvature of `A`
take values fixed by the adjoint action, `a` be a tensorial one-form with `d_A a = 0`, and `λ` a
linear functional on the tensorial two-forms with `λ(d_A b) = -Ω(a, b)`. Every point of the base has
an open neighbourhood `U` with a frame `v ↦ ζ_v` of `ad P` and a section `ξ` of `ad P` such that
`λ((π^* f) ζ_v) = ∫_Σ κ((π^* f) ζ_v, ξ)` for all two-forms `f` supported in `U`. -/
private theorem exists_frame_forall_apply_baseFormSMul_eq (hκs : ∀ u v, κ u v = κ v u)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A)
    (hF : ∀ (g : G) x v, Lie.adjointContinuousLinearMap (I := IG) g
      ((gaugeCurvature β A).val x v) = (gaugeCurvature β A).val x v)
    {a : adTensorialForms G P IB IG 1} (ha : a ∈ LinearMap.ker (adCovariantExtDeriv hβ hA))
    (l : Module.Dual ℝ (adTensorialForms G P IB IG 2))
    (hl : ∀ b, l (adCovariantExtDeriv hβ hA b) = -atiyahBottForm hκ o a b) (b₀ : B) :
    ∃ U : Set B, IsOpen U ∧ b₀ ∈ U ∧ ∃ Z : EG →ₗ[ℝ] adTensorialForms G P IB IG 0,
      (∀ x, proj G P x ∈ U → ∃ g : G, ∀ v,
        (Z v : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
          Lie.adjointContinuousLinearMap (I := IG) g v) ∧
      ∃ ξ : adTensorialForms G P IB IG 0, ∀ (v : EG) (f : SmoothForm IB B ℝ 2),
        tsupport (α := EB [⋀^Fin 2]→L[ℝ] ℝ) f.val ⊆ U →
          l (baseFormSMul f (Z v)) =
            SmoothForm.integralTopFormₗ o (adPairing κ hκ (baseFormSMul f (Z v)) ξ) := by
  -- A local primitive `η` of `a`, and a parallel frame over a disc where it is one.
  obtain ⟨η, hη⟩ := exists_eventually_adCovariantDeriv_val_eq hκ hβ hκs hκ' hA hF ha b₀
  obtain ⟨V, hV, hbV, hVη, Z, hframe, hpar⟩ := hA.exists_parallelFrame_of_forall_adjoint hβ hF hη
  obtain ⟨W, hbW, hWV, ⟨Ψ⟩⟩ := exists_opens_subset_diffeomorph_euclideanSpace (n := ⊤)
    (BoundarylessManifold.isInteriorPoint (I := IB) (x := b₀)) (hV.mem_nhds hbV)
  let Φ : EB ≃ₘ⟮𝓘(ℝ, EB), IB⟯ W := (toEuclidean (E := EB)).toDiffeomorph.trans Ψ.symm
  -- Subtracting the pairing with `η` removes the boundary term over the disc.
  let l' : Module.Dual ℝ (adTensorialForms G P IB IG 2) :=
    l - SmoothForm.integralTopFormₗ o ∘ₗ (adPairing (k := 2) (l := 0) κ hκ).flip η
  have hl' (c) : l' c = l c - SmoothForm.integralTopFormₗ o (adPairing κ hκ c η) := rfl
  obtain ⟨w, hw⟩ := exists_forall_apply_baseFormSMul_eq o hκ' W.isOpen ⟨b₀, hbW⟩ Z l'
    fun v f hfW h0 ↦ by
      obtain ⟨b, -, hbW', hdb⟩ :=
        exists_mextDeriv_eq_of_tsupport_subset_of_integralTopForm_eq_zero (k := 1) o Φ
          (isClosed_tsupport _).isCompact hfW h0
      have hf : baseFormSMul f (Z v) = adCovariantExtDeriv hβ hA (baseFormSMul b (Z v)) := by
        rw [hA.adCovariantExtDeriv_baseFormSMul hβ b (Z v) fun x hx ↦ hpar v x (hWV (hbW' hx))]
        exact congrArg (baseFormSMul · (Z v)) (Subtype.ext (by rw [mextDerivₗ_apply, hdb]))
      -- `Ω(d_A η - a, (π^* b) ζ_v) = 0`, as `d_A η = a` over the support of `b`.
      have hΩ : atiyahBottForm hκ o (adCovariantDeriv hβ hA η - a) (baseFormSMul b (Z v)) = 0 := by
        have h : adPairing κ hκ (adCovariantDeriv hβ hA η - a) (baseFormSMul b (Z v)) = 0 := by
          refine Subtype.ext (funext fun y ↦ adPairing_val_eq_zero fun x hx ↦ ?_)
          by_cases hy : y ∈ tsupport (α := EB [⋀^Fin 1]→L[ℝ] ℝ) b.val
          · exact .inl (by rw [Submodule.coe_sub, Submodule.coe_sub, Pi.sub_apply,
              hVη (hWV (hbW' hy)) x hx, sub_self])
          · subst hx
            exact .inr (baseFormSMul_val_eq_zero_of_notMem_tsupport b (Z v) hy)
        rw [atiyahBottForm_apply, h, ← SmoothForm.integralTopFormₗ_apply, map_zero]
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at hΩ
      rw [hl', hf, hl, integralTopFormₗ_adPairing_adCovariantExtDeriv hκ o hβ hκs hA, hΩ, sub_self]
  refine ⟨W, W.isOpen, hbW, Z, fun x hx ↦ hframe x (hWV hx), Z w + η, fun v f hf ↦ ?_⟩
  have h := hw v f hf
  rw [hl', sub_eq_iff_eq_add] at h
  -- The pairing of two frame sections is constant over the disc.
  have hZ : adPairing κ hκ (baseFormSMul f (Z v)) (Z w) = κ w v • f :=
    adPairing_baseFormSMul_left_eq_smul (hκ := hκ) f (Z v) (Z w) fun x hx ↦ by
      obtain ⟨g, hg⟩ := hframe x (hWV (hf hx))
      rw [hg, hg]
      exact (hκ g v w).trans (hκs v w)
  rw [h, map_add, map_add, hZ, map_smul, SmoothForm.integralTopFormₗ_apply _ f, smul_eq_mul,
    mul_comm]

/-- **Functionals on two-forms with a prescribed boundary term.** Let `P → Σ` be a principal bundle
over a closed oriented surface, `κ` a symmetric nondegenerate invariant bilinear form on the Lie
algebra and `A` a connection form whose curvature takes values fixed by the adjoint action, for
instance a flat connection. Let `a` be a tensorial one-form with `d_A a = 0` and `λ` a linear
functional on the tensorial two-forms with `λ(d_A b) = -Ω(a, b)` for every tensorial one-form `b`.
Then `a = d_A ξ` for a section `ξ` of `ad P` with `λ(c) = ∫_Σ κ(c, ξ)` for every tensorial two-form
`c`. No continuity of `λ` is assumed. -/
theorem exists_adCovariantDeriv_eq_forall_apply_eq (hκs : ∀ u v, κ u v = κ v u)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A)
    (hF : ∀ (g : G) x v, Lie.adjointContinuousLinearMap (I := IG) g
      ((gaugeCurvature β A).val x v) = (gaugeCurvature β A).val x v)
    {a : adTensorialForms G P IB IG 1} (ha : a ∈ LinearMap.ker (adCovariantExtDeriv hβ hA))
    (l : Module.Dual ℝ (adTensorialForms G P IB IG 2))
    (hl : ∀ b, l (adCovariantExtDeriv hβ hA b) = -atiyahBottForm hκ o a b) :
    ∃ ξ : adTensorialForms G P IB IG 0, adCovariantDeriv hβ hA ξ = a ∧
      ∀ c, l c = SmoothForm.integralTopFormₗ o (adPairing κ hκ c ξ) := by
  -- Finitely many of the local forms cover the base; a subordinate partition of unity.
  choose U hU hbU Z hframe ξ hξ using
    exists_frame_forall_apply_baseFormSMul_eq hκ o hβ hκs hκ' hA hF ha l hl
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU fun b _ ↦ mem_iUnion.2 ⟨b, hbU b⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := IB) isClosed_univ
    (fun i : t ↦ U i) (fun i ↦ hU i) fun b hb ↦ by
      obtain ⟨i, hi, hbi⟩ := mem_iUnion₂.1 (ht hb)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hbi⟩
  -- Over each `U_i` a two-form expands in the frame, with a basis and its `κ`-dual basis.
  have hN : κ.toBilinForm.Nondegenerate := .ofSeparatingLeft hκ'
  set e := Module.finBasis ℝ EG
  have hrep (c) := apply_eq_integralTopFormₗ_adPairing hκ o ρ hρ (fun i : t ↦ Z i) e
    (κ.toBilinForm.dualBasis hN e) (fun i ↦ ξ i) l (fun i v f hf ↦ hξ i v f hf) c
    fun i x hx v ↦ by
      obtain ⟨g, hg⟩ := hframe i x hx
      simp only [hg]
      exact Lie.sum_apply_adjointContinuousLinearMap_dualBasis_smul_eq hκ hκs hN _ g _
  refine ⟨_, ?_, hrep⟩
  -- `Ω(d_A ξ, b) = -∫ κ(d_A b, ξ) = -λ(d_A b) = Ω(a, b)` for every `b`.
  refine sub_eq_zero.1 ((atiyahBottForm_nondegenerate hκ o hκs hκ').1 _ fun b ↦ ?_)
  have h := hrep (adCovariantExtDeriv hβ hA b)
  rw [hl, integralTopFormₗ_adPairing_adCovariantExtDeriv hκ o hβ hκs hA, neg_inj] at h
  rw [map_sub, LinearMap.sub_apply, h, sub_self]

end TauCeti.PrincipalBundle
