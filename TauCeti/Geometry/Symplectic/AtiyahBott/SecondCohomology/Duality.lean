/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.AtiyahBott.SecondCohomology
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Parallel.Frame
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Manifold.ContMDiff.Parametrization
import TauCeti.Geometry.Manifold.DeRham.Integration.Localization
import TauCeti.Geometry.Manifold.FiberBundle.Principal.AdPairing.LocalFrame

/-!
# Duality `H²_A ≃ (H⁰_A)*` for a curvature fixed by the adjoint action over a closed surface

Let `P → Σ` be a smooth principal `G`-bundle over a closed oriented surface, `κ` a symmetric
nondegenerate bilinear form on the Lie algebra `𝔤` invariant under the adjoint action, and `A` a
connection form whose curvature `F_A` takes values fixed by the adjoint action of `G`, hence in the
centre of `𝔤`: a flat connection, or a connection of constant central curvature
`F_A = X ⊗ vol_Σ` with `X` fixed by the adjoint action. The second cohomology
`H²_A(Σ; ad P) = Ω²(Σ; ad P) / im d_A` (`TauCeti.PrincipalBundle.adCohomologyTwo`) pairs with
the parallel sections `H⁰_A(Σ; ad P) = ker d_A` by `([c], ξ) ↦ ∫_Σ κ(c, ξ)`
(`TauCeti.PrincipalBundle.adCohomologyTwo.poincarePairing`). This file proves that the map
`H²_A → (H⁰_A)*` of the pairing is injective, and bijective when `Σ` is preconnected, with no
further hypothesis on the structure group
(`TauCeti.PrincipalBundle.adCohomologyTwo.poincarePairing_injective`,
`TauCeti.PrincipalBundle.adCohomologyTwo.poincarePairing_bijective`).
The curvature of the connection that `A` induces on `ad P` is `[F_A, ·] = 0`, so this is twisted
Poincaré duality in top degree for the flat local system `ad P`. For a commutative structure group
the adjoint action is trivial, so it holds for every connection
(`TauCeti.PrincipalBundle.adCohomologyTwo.poincarePairing_bijective_of_isMulCommutative`).

Surjectivity holds for every connection once `H⁰_A` is finite-dimensional, as it is over a
preconnected base (`adCohomologyTwo.poincarePairing_surjective`). Injectivity follows from a
representation theorem: **every linear functional `λ` on `H²_A` is integration against a parallel
section**, `λ [c] = ∫_Σ κ(c, ξ)` for some `ξ ∈ H⁰_A`
(`TauCeti.PrincipalBundle.adCohomologyTwo.exists_mem_ker_forall_apply_mk_eq`). So a class pairing
to zero with every parallel section is killed by every functional, and is zero. The proof uses
local parallel frames of `ad P`, and reduces to real forms through them:

* **Local flattening.** The curvature is the pullback `π^* c` of a two-form `c` on the surface
  with fixed values. Near each point `c = dα` for a one-form `α` with fixed values, and the
  connection `A - π^* α` is flat there
  (`IsConnectionForm.exists_eventually_gaugeCurvature_add_eq_zero_of_forall_adjoint`, in the
  namespace `TauCeti.PrincipalBundle`). Its local parallel frames of `ad P` are parallel for `A`,
  because adding a one-form with central values does not change the covariant derivative of
  sections of `ad P`
  (`TauCeti.PrincipalBundle.IsConnectionForm.exists_parallelFrame_of_forall_adjoint`).
* **Parallel charts.** So every point has arbitrarily small open neighbourhoods `U` diffeomorphic
  to the plane, with a frame `v ↦ ζ_v` of `ad P` parallel over `U`.
* **Local exactness.** For a real two-form `f` supported in such a `U`, `d_A ((π^* b) ζ_v)` is
  `(π^* db) ζ_v` when `b` is supported in `U`
  (`TauCeti.PrincipalBundle.IsConnectionForm.adCovariantExtDeriv_baseFormSMul`), so `(π^* f) ζ_v`
  is exact as soon as `f = db` for a one-form `b` supported in `U`, that is, as soon as
  `∫_Σ f = 0` (`TauCeti.exists_mextDeriv_eq_of_tsupport_subset_of_integralTopForm_eq_zero`). So
  `λ [(π^* f) ζ_v] = (∫_Σ f) κ(w, v)` for a vector `w` of the Lie algebra depending only on the
  chart (`TauCeti.PrincipalBundle.exists_forall_apply_baseFormSMul_eq`).
* **Gluing.** On the overlap of two charts the parallel sections `ζ_w` and `ζ'_{w'}` that these
  vectors define agree: both are parallel, so it suffices to compare them at one point, which a bump
  form concentrated near that point does through `λ`. A partition of unity glues them into one
  parallel section `ξ`.
* **Representation.** In a chart every tensorial two-form is a combination `Σ_k (π^* f_k) ζ_{e_k}`
  over a basis `e_k`, so `λ [c] = ∫_Σ κ(c, ξ)` follows from the local formula.

For a disconnected structure group the centre of `𝔤` need not consist of fixed vectors, and a
curvature with central but not fixed values is not treated here.

## Main results

All in the namespace `TauCeti.PrincipalBundle.adCohomologyTwo`, for a connection form whose
curvature takes values fixed by the adjoint action.

* `exists_mem_ker_forall_apply_mk_eq`: every functional on `H²_A` is integration against a
  parallel section.
* `poincarePairing_injective`: the pairing `H²_A → (H⁰_A)*` is injective.
* `poincarePairing_bijective`, `poincarePairingEquiv`: over a closed preconnected oriented surface
  it is a linear isomorphism.
* `poincarePairing_bijective_of_isMulCommutative`: for a commutative structure group it is
  bijective for every connection form.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §1.2 (the duality
  `H²_A ≅ (H⁰_A)*` of the deformation complex of a flat connection, and the central constant
  curvature `X_P ⊗ vol_Σ` of a central Yang–Mills connection).
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, §§5 and 7 (Poincaré
  duality in top degree, and cohomology with values in a flat bundle).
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

/-- A **parallel chart** of a connection form `A`: an open set `U` of the base diffeomorphic to
the model space, with a frame `v ↦ ζ_v` of the adjoint bundle whose sections are parallel at every
point over `U`. -/
private structure ParallelChart (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (β : EG →L[ℝ] EG →L[ℝ] EG) where
  /-- The open set of the base. -/
  U : TopologicalSpace.Opens B
  /-- A diffeomorphism from the model space onto `U`. -/
  Φ : EB ≃ₘ⟮𝓘(ℝ, EB), IB⟯ U
  /-- The frame of the adjoint bundle. -/
  Z : EG →ₗ[ℝ] adTensorialForms G P IB IG 0
  frame : ∀ x, proj G P x ∈ U → ∃ g : G, ∀ v,
    (Z v : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
      Lie.adjointContinuousLinearMap (I := IG) g v
  parallel : ∀ v x, proj G P x ∈ U →
    (gaugeCovariantDeriv β A (Z v : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0)).val
      x = 0

/-! ### Parallel charts -/

omit [CompactSpace B] in
include hβ in
/-- **Parallel charts exist.** For a connection form whose curvature takes values fixed by the
adjoint action, every point has parallel charts inside any of its neighbourhoods. -/
private theorem exists_parallelChart (hA : IsConnectionForm A)
    (hF : ∀ (g : G) x v, Lie.adjointContinuousLinearMap (I := IG) g
      ((gaugeCurvature β A).val x v) = (gaugeCurvature β A).val x v)
    (b : B) {N : Set B} (hN : N ∈ 𝓝 b) :
    ∃ C : ParallelChart A β, b ∈ C.U ∧ (C.U : Set B) ⊆ N := by
  obtain ⟨U, hU, hbU, hUN, Z, hframe, hpar⟩ :=
    hA.exists_parallelFrame_of_forall_adjoint hβ hF hN
  obtain ⟨W, hbW, hWU, ⟨Ψ⟩⟩ := exists_opens_subset_diffeomorph_euclideanSpace (n := ⊤)
    (BoundarylessManifold.isInteriorPoint (I := IB) (x := b)) (hU.mem_nhds hbU)
  exact ⟨⟨W, (toEuclidean (E := EB)).toDiffeomorph.trans Ψ.symm, Z,
    fun x hx ↦ hframe x (hWU hx), fun v x hx ↦ hpar v x (hWU hx)⟩, hbW, hWU.trans hUN⟩

namespace ParallelChart

/-- **Local exactness.** Over a parallel chart of a connection form `A`, the product `(π^* f) ζ_v`
of a real two-form `f` supported in the chart with a frame section is `d_A`-exact as soon as the
integral of `f` vanishes. -/
private theorem baseFormSMul_mem_range (hA : IsConnectionForm A) (C : ParallelChart A β) (v : EG)
    {f : SmoothForm IB B ℝ 2} (hfU : tsupport (α := EB [⋀^Fin 2]→L[ℝ] ℝ) f.val ⊆ C.U)
    (h0 : integralTopForm o f.val = 0) :
    baseFormSMul f (C.Z v) ∈ LinearMap.range (adCovariantExtDeriv hβ hA) := by
  obtain ⟨b, -, hbU, hdb⟩ := exists_mextDeriv_eq_of_tsupport_subset_of_integralTopForm_eq_zero
    (k := 1) o C.Φ (isClosed_tsupport _).isCompact hfU h0
  refine ⟨baseFormSMul b (C.Z v), ?_⟩
  rw [hA.adCovariantExtDeriv_baseFormSMul hβ b (C.Z v) fun x hx ↦ C.parallel v x (hbU hx)]
  exact congrArg (baseFormSMul · (C.Z v)) (Subtype.ext (by rw [mextDerivₗ_apply, hdb]))

omit [CompactSpace B] in
include hκ in
/-- **Compatibility of the local forms.** On the overlap of two parallel charts of a connection
whose curvature takes values fixed by the adjoint action, the sections `ζ_w` and `ζ'_{w'}` attached
to a functional on `H²_A` by the local formula agree. Comparing `ζ_v` with `ζ'_u` for
`ζ_v(x) = ζ'_u(x)`, which agree near `x` as both are parallel, through a form of integral one
concentrated near `x` gives `κ(w, v) = κ(w', u)`. -/
private theorem apply_eq_apply (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A)
    (hF : ∀ (g : G) x v, Lie.adjointContinuousLinearMap (I := IG) g
      ((gaugeCurvature β A).val x v) = (gaugeCurvature β A).val x v) (C C' : ParallelChart A β)
    (l : Module.Dual ℝ (adCohomologyTwo hβ hA)) {w w' : EG}
    (hw : ∀ (v : EG) (f : SmoothForm IB B ℝ 2), tsupport (α := EB [⋀^Fin 2]→L[ℝ] ℝ) f.val ⊆ C.U →
      l (adCohomologyTwo.mk hβ hA (baseFormSMul f (C.Z v))) = integralTopForm o f.val * κ w v)
    (hw' : ∀ (v : EG) (f : SmoothForm IB B ℝ 2),
      tsupport (α := EB [⋀^Fin 2]→L[ℝ] ℝ) f.val ⊆ C'.U →
        l (adCohomologyTwo.mk hβ hA (baseFormSMul f (C'.Z v))) =
          integralTopForm o f.val * κ w' v)
    {x : ManifoldTotalSpace G P} (hx : proj G P x ∈ C.U) (hx' : proj G P x ∈ C'.U) :
    (C.Z w : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
      (C'.Z w' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 := by
  obtain ⟨g, hg⟩ := C.frame x hx
  obtain ⟨g', hg'⟩ := C'.frame x hx'
  refine sub_eq_zero.1 (hκ' _ fun y ↦ ?_)
  -- The frame vectors `v` and `u` with `ζ_v(x) = ζ'_u(x) = y`.
  set v : EG := Lie.adjointContinuousLinearMap (I := IG) g⁻¹ y
  set u : EG := Lie.adjointContinuousLinearMap (I := IG) g'⁻¹ y
  have hv : (C.Z v : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 = y := by
    rw [hg]
    exact Lie.adjointContinuousLinearMap_adjointContinuousLinearMap_inv (I := IG) g y
  have hu : (C'.Z u : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 = y := by
    rw [hg']
    exact Lie.adjointContinuousLinearMap_adjointContinuousLinearMap_inv (I := IG) g' y
  -- The difference `ζ_v - ζ'_u` is parallel over the overlap and vanishes at `x`, hence near it.
  set ζ : adTensorialForms G P IB IG 0 := C.Z v - C'.Z u
  have hζval (x' : ManifoldTotalSpace G P) :
      (ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x' 0 =
        (C.Z v : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x' 0 -
          (C'.Z u : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x' 0 := by
    simpa only [evalAdTensorialForms_apply] using
      map_sub (evalAdTensorialForms IB IG x') (C.Z v) (C'.Z u)
  have hζd (x' : ManifoldTotalSpace G P) (hx' : proj G P x' ∈ C.U ⊓ C'.U) :
      (gaugeCovariantDeriv β A (ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0)).val
        x' = 0 := by
    rw [Submodule.coe_sub, map_sub, Submodule.coe_sub, Pi.sub_apply, C.parallel v x' hx'.1,
      C'.parallel u x' hx'.2, sub_self]
  have hO := hA.eventually_apply_eq_zero_of_gaugeCovariantDeriv_eq_zero_of_forall_adjoint hβ hF
    (mem_adTensorialForms.1 ζ.property) (C.U ⊓ C'.U).isOpen hζd ⟨hx, hx'⟩
    (by rw [hζval, hv, hu, sub_self])
  -- So the local formulas give `κ(w, v) = κ(w', u)`.
  have h := eq_of_forall_apply_baseFormSMul_eq o (l ∘ₗ adCohomologyTwo.mk hβ hA) C.U.isOpen
    C'.U.isOpen (hw v) (hw' u) hx hx'
    (hO.mono fun b hb y hy ↦ sub_eq_zero.1 ((hζval y).symm.trans (hb y hy)))
  -- Through the frames, `κ(ζ_w(x), y) = κ(w, v)` and `κ(ζ'_{w'}(x), y) = κ(w', u)`.
  have e₁ : κ ((C.Z w : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) y =
      κ w v := by
    rw [← hv, hg w, hg v, hκ]
  have e₂ : κ ((C'.Z w' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) y =
      κ w' u := by
    rw [← hu, hg' w', hg' u, hκ]
  rw [map_sub, sub_apply, e₁, e₂, h, sub_self]

end ParallelChart

/-! ### The representation theorem -/

namespace adCohomologyTwo

omit [FiniteDimensional ℝ EB] [CompactSpace B] [T2Space B] [IB.Boundaryless] in
/-- **Gluing.** Frame sections `ζ^i_{w_i}` of parallel charts covering the base, which agree on the
overlaps, glue through a subordinate partition of unity to a parallel section of `ad P` equal to
`ζ^i_{w_i}` over each chart. -/
private theorem exists_mem_ker_forall_apply_eq (hA : IsConnectionForm A) {ι : Type*} [Finite ι]
    (C : ι → ParallelChart A β) (hcover : ∀ b, ∃ i, b ∈ (C i).U)
    (ρ : SmoothPartitionOfUnity ι IB B) (hρ : ρ.IsSubordinate fun i ↦ ((C i).U : Set B))
    (w : ι → EG)
    (hcompat : ∀ i j x, proj G P x ∈ (C i).U → proj G P x ∈ (C j).U →
      ((C i).Z (w i) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
        ((C j).Z (w j) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) :
    ∃ ξ ∈ LinearMap.ker (adCovariantDeriv hβ hA), ∀ i x, proj G P x ∈ (C i).U →
      (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
        ((C i).Z (w i) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 := by
  have := Fintype.ofFinite ι
  -- Near every point over a chart, the glued section `Σ_i ρ_i ζ^i_{w_i}` is the frame section.
  have hev {i : ι} {x : ManifoldTotalSpace G P} (hx : proj G P x ∈ (C i).U) :=
    eventually_sum_baseFormSMul_ofFunction_val_eq ρ hρ (fun i ↦ (C i).Z (w i)) hcompat
      (C i).U.isOpen hx
  refine ⟨_, (mem_ker_adCovariantDeriv_iff hβ hA).2 (Subtype.ext (funext fun x ↦ ?_)),
    fun i x hx ↦ DFunLike.congr_fun (hev hx).self_of_nhds 0⟩
  obtain ⟨i, hi⟩ := hcover (proj G P x)
  -- Near `x` the glued section is `ζ^i_{w_i}`, which is parallel at `x`.
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [gaugeCovariantDeriv_val, mextDeriv_congr_of_eventuallyEq (hev hi), (hev hi).self_of_nhds,
    ← gaugeCovariantDeriv_val, (C i).parallel (w i) x hi, SmoothBundleForm.val_zero_apply,
    zero_apply]

/-- **Every functional on `H²_A` is integration against a parallel section.** For a connection
form `A` over a closed oriented surface whose curvature takes values fixed by the adjoint action,
for instance a flat connection, and for a symmetric nondegenerate invariant `κ`, every linear
functional `λ` on `H²_A(Σ; ad P)` is `[c] ↦ ∫_Σ κ(c, ξ)` for a parallel section
`ξ ∈ H⁰_A(Σ; ad P)`. -/
theorem exists_mem_ker_forall_apply_mk_eq (hκs : ∀ u v, κ u v = κ v u)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A)
    (hF : ∀ (g : G) x v, Lie.adjointContinuousLinearMap (I := IG) g
      ((gaugeCurvature β A).val x v) = (gaugeCurvature β A).val x v)
    (l : Module.Dual ℝ (adCohomologyTwo hβ hA)) :
    ∃ ξ ∈ LinearMap.ker (adCovariantDeriv hβ hA), ∀ c : adTensorialForms G P IB IG 2,
      l (mk hβ hA c) = integralTopForm o (adPairing κ hκ c ξ).val := by
  -- Finitely many parallel charts cover the base; a subordinate partition of unity.
  have hC (b : B) : ∃ C : ParallelChart A β, b ∈ C.U :=
    (exists_parallelChart hβ hA hF b univ_mem).imp fun _ h ↦ h.1
  choose C hbC using hC
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun b ↦ ((C b).U : Set B))
    (fun b ↦ (C b).U.isOpen) (fun b _ ↦ mem_iUnion.2 ⟨b, hbC b⟩)
  have hcover (b : B) : ∃ i : t, b ∈ (C i).U := by
    obtain ⟨i, hi, hbi⟩ := mem_iUnion₂.1 (ht (mem_univ b))
    exact ⟨⟨i, hi⟩, hbi⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := IB) isClosed_univ
    (fun i : t ↦ ((C i).U : Set B)) (fun i ↦ (C i).U.isOpen)
    (fun b _ ↦ mem_iUnion.2 (hcover b))
  -- The local forms of `l`, and the parallel section they glue to.
  choose w hw using fun i : t ↦ exists_forall_apply_baseFormSMul_eq o hκ' (C i).U.isOpen
    ⟨i, hbC i⟩ (C i).Z (l ∘ₗ mk hβ hA) fun v f hfU h0 ↦ by
      rw [LinearMap.comp_apply,
        (mk_eq_zero_iff hβ hA _).2 ((C i).baseFormSMul_mem_range o hβ hA v hfU h0), map_zero]
  obtain ⟨ξ, hξ, hξU⟩ := exists_mem_ker_forall_apply_eq hβ hA (fun i : t ↦ C i) hcover ρ hρ w
    fun i j x hi hj ↦ (C i).apply_eq_apply hκ o hβ hκ' hA hF (C j) l (hw i) (hw j) hi hj
  refine ⟨ξ, hξ, fun c ↦ ?_⟩
  -- Over each chart `c` expands in the parallel frame, with a basis and its `κ`-dual basis.
  have hN : κ.toBilinForm.Nondegenerate := .ofSeparatingLeft hκ'
  refine (apply_eq_integralTopFormₗ_adPairing hκ o ρ hρ (fun i : t ↦ (C i).Z) hN
    (Module.finBasis ℝ EG) w hξU (l ∘ₗ mk hβ hA) hw c fun i x hx v ↦ ?_).trans
      (SmoothForm.integralTopFormₗ_apply _ _)
  obtain ⟨g, hg⟩ := (C i).frame x hx
  simp only [hg]
  exact Lie.sum_apply_adjointContinuousLinearMap_dualBasis_smul_eq hκ hκs hN _ g _

/-- **Injectivity of the pairing for a curvature fixed by the adjoint action.** For a connection
form over a closed oriented surface whose curvature takes values fixed by the adjoint action, for
instance a flat connection, and for a symmetric nondegenerate invariant `κ`, a class of
`H²_A(Σ; ad P)` pairing to zero with every parallel section is zero. -/
theorem poincarePairing_injective (hκs : ∀ u v, κ u v = κ v u)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A)
    (hF : ∀ (g : G) x v, Lie.adjointContinuousLinearMap (I := IG) g
      ((gaugeCurvature β A).val x v) = (gaugeCurvature β A).val x v) :
    Injective (poincarePairing hκ o hβ hκs hA) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨c, rfl⟩ := mk_surjective hβ hA x
  -- Every functional kills the class, since it is integration against a parallel section.
  -- Instance search for the projectivity of this quotient times out; supply its freeness.
  have : Module.Free ℝ (adCohomologyTwo hβ hA) := Module.Free.of_divisionRing ℝ _
  refine (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun l ↦ ?_
  obtain ⟨ξ, hξ, hl⟩ := exists_mem_ker_forall_apply_mk_eq hκ o hβ hκs hκ' hA hF l
  rw [hl, ← poincarePairing_mk_apply hκ o hβ hκs hA c ⟨ξ, hξ⟩, hx, LinearMap.zero_apply]

/-- **Duality `H²_A ≃ (H⁰_A)*` for a curvature fixed by the adjoint action**: over a closed
preconnected oriented surface, for a connection form whose curvature takes values fixed by the
adjoint action, for instance a flat connection, and for a symmetric nondegenerate invariant `κ`,
the pairing `H²_A(Σ; ad P) → H⁰_A(Σ; ad P)*`, `[c] ↦ (ξ ↦ ∫_Σ κ(c, ξ))`, is bijective. -/
theorem poincarePairing_bijective [PreconnectedSpace B]
    (hκs : ∀ u v, κ u v = κ v u) (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A)
    (hF : ∀ (g : G) x v, Lie.adjointContinuousLinearMap (I := IG) g
      ((gaugeCurvature β A).val x v) = (gaugeCurvature β A).val x v) :
    Bijective (poincarePairing hκ o hβ hκs hA) := by
  have := IG.t2Space_of_lieGroup (G := G) ∞
  have : FiniteDimensional ℝ (LinearMap.ker (adCovariantDeriv hβ hA)) :=
    hA.finiteDimensional_ker_adCovariantDeriv hβ
  exact ⟨poincarePairing_injective hκ o hβ hκs hκ' hA hF,
    poincarePairing_surjective hκ o hβ hκs hκ' hA⟩

/-- The **duality isomorphism `H²_A ≃ (H⁰_A)*` for a curvature fixed by the adjoint action**,
given by the pairing `[c] ↦ (ξ ↦ ∫_Σ κ(c, ξ))` over a closed preconnected oriented surface, for a
connection form whose curvature takes values fixed by the adjoint action and a symmetric
nondegenerate invariant `κ`. -/
def poincarePairingEquiv [PreconnectedSpace B] (hκs : ∀ u v, κ u v = κ v u)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A)
    (hF : ∀ (g : G) x v, Lie.adjointContinuousLinearMap (I := IG) g
      ((gaugeCurvature β A).val x v) = (gaugeCurvature β A).val x v) :
    adCohomologyTwo hβ hA ≃ₗ[ℝ] Module.Dual ℝ (LinearMap.ker (adCovariantDeriv hβ hA)) :=
  .ofBijective _ (poincarePairing_bijective hκ o hβ hκs hκ' hA hF)

@[simp]
theorem poincarePairingEquiv_apply [PreconnectedSpace B]
    (hκs : ∀ u v, κ u v = κ v u) (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A)
    (hF : ∀ (g : G) x v, Lie.adjointContinuousLinearMap (I := IG) g
      ((gaugeCurvature β A).val x v) = (gaugeCurvature β A).val x v)
    (x : adCohomologyTwo hβ hA) :
    poincarePairingEquiv hκ o hβ hκs hκ' hA hF x = poincarePairing hκ o hβ hκs hA x :=
  (rfl)

/-- **Duality `H²_A ≃ (H⁰_A)*` for a commutative structure group**: its adjoint action is trivial,
so the curvature of every connection form takes fixed values, and over a closed preconnected
oriented surface the pairing `H²_A(Σ; ad P) → H⁰_A(Σ; ad P)*` is bijective. -/
theorem poincarePairing_bijective_of_isMulCommutative [PreconnectedSpace B] [IsMulCommutative G]
    (hκs : ∀ u v, κ u v = κ v u) (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A) :
    Bijective (poincarePairing hκ o hβ hκs hA) :=
  poincarePairing_bijective hκ o hβ hκs hκ' hA fun g _ _ ↦
    Lie.adjointContinuousLinearMap_apply_of_isMulCommutative g _

end adCohomologyTwo

end TauCeti.PrincipalBundle
