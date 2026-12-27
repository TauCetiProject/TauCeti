/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue
public import TauCeti.Geometry.Manifold.Submersion.EhresmannConnection.Contractible
public import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.GroupAction.Restrict
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Riemannian.Invariant
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# Equivariant trivializations over contractible open sets

Let a compact group `G` act smoothly on a σ-compact manifold `P`, and let `f : P → U` be a proper
`G`-invariant smooth submersion onto a contractible open subset `U` of a finite-dimensional real
vector space. This file proves that `P` is equivariantly a product: for `c₀ ∈ U` and the fibre
`L = f⁻¹(c₀)`, there is a diffeomorphism `Ψ : L × U ≃ P` with `f (Ψ (z, c)) = c`,
`Ψ (z, c₀) = z` and `Ψ (g • z, c) = g • Ψ (z, c)`
(`Manifold.IsSubmersion.exists_equivariant_diffeomorph_prod_of_contractibleSpace`).

The second form concerns an invariant map `μ : M → F` on a `G`-manifold and a contractible open
set `U ⊆ F` of values over which `μ` is proper and every point is a regular point. All the levels
`μ⁻¹(c)`, `c ∈ U`, are then identified with `μ⁻¹(c₀)` at once, by a single equivariant
diffeomorphism `μ⁻¹(c₀) × U ≃ μ⁻¹(U)` over `U`
(`TauCeti.Manifold.exists_equivariant_diffeomorph_prod_of_contractibleSpace`). For two levels joined
by a segment in `U`, with `μ` proper on `M`, the flow of
`TauCeti.Manifold.exists_equivariant_diffeomorph_levels` moves one to the other.

For an invariant Riemannian metric on `P`, the orthogonal complements of the vertical spaces form
an Ehresmann connection preserved by `G`, so the trivialization defined by this connection
(`TauCeti.IsEhresmannConnection.exists_diffeomorph_prod_of_contractibleSpace`) is equivariant.

## Main results

* `Manifold.IsSubmersion.exists_equivariant_diffeomorph_prod_of_contractibleSpace`: an invariant
  proper submersion over a contractible open set is equivariantly trivial.
* `TauCeti.Manifold.exists_equivariant_diffeomorph_prod_of_contractibleSpace`: the levels of an
  invariant map over a contractible open set of regular values are equivariantly identified.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer
  (1993), Section 9 (parallel transport, complete connections and Ehresmann's fibration theorem).
* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press (1972),
  Chapter VI (invariant Riemannian metrics of smooth compact group actions).
-/

public section

open Bundle Function Manifold Set TopologicalSpace
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
  (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [ChartedSpace H' G] [IsManifold J ∞ G]
  {EL : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL]
  {HL : Type*} [TopologicalSpace HL] {IL : ModelWithCorners ℝ EL HL}
  {L : Type*} [TopologicalSpace L] [ChartedSpace HL L] [SMul G L]

omit [FiniteDimensional ℝ E] in
/-- An isometry over the base preserves the orthogonal complements of the vertical spaces. -/
private theorem mfderiv_smul_mem_orthogonal_ker {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] {f : P → B}
    [RiemannianBundle (fun x : P ↦ TangentSpace I x)] {G : Type*} [Group G] [MulAction G P]
    [ContMDiffConstSMul I ∞ G P]
    (hinner : ∀ (g : G) x (v w : TangentSpace I x),
      inner ℝ (mfderiv I I (fun y : P ↦ g • y) x v)
        (mfderiv I I (fun y : P ↦ g • y) x w) = inner ℝ v w)
    (hf : MDifferentiable I IB f) (hfG : ∀ (g : G) x, f (g • x) = f x) (g : G) (x : P)
    {v : TangentSpace I x} (hv : v ∈ (mfderiv I IB f x).kerᗮ) :
    mfderiv I I (fun y : P ↦ g • y) x v ∈ (mfderiv I IB f (g • x)).kerᗮ := by
  have hg : MDifferentiable I I (fun y : P ↦ g • y) :=
    (contMDiff_const_smul (n := ∞) g).mdifferentiable (by simp)
  have hsurj : Surjective (mfderiv I I (fun y : P ↦ g • y) x) := by
    have := ((Diffeomorph.constSmul I ∞ g : P ≃ₘ⟮I, I⟯ P).isInvertible_mfderiv
      (by simp) (x := x)).surjective
    rwa [Diffeomorph.coe_constSmul] at this
  have hcomp := mfderiv_comp x (hf (g • x)) (hg x)
  rw [show f ∘ (fun y : P ↦ g • y) = f from funext (hfG g)] at hcomp
  refine (Submodule.mem_orthogonal _ _).2 fun w hw ↦ ?_
  obtain ⟨w, rfl⟩ := hsurj w
  rw [hinner]
  exact (Submodule.mem_orthogonal _ _).1 hv w
    (LinearMap.mem_ker.2 ((DFunLike.congr_fun hcomp w).trans (LinearMap.mem_ker.1 hw)))

/-- **Invariant proper submersions over contractible open sets are equivariantly trivial.** Let a
compact group `G` act smoothly on a σ-compact boundaryless manifold `P`, let `U` be a contractible
open subset of a finite-dimensional real vector space, and let `f : P → U` be a `G`-invariant proper
smooth submersion. Let `i : L → P` be a `G`-equivariant smooth embedding with image the fibre over
`c₀ ∈ U`. Then there is a `G`-equivariant diffeomorphism `Ψ : L × U ≃ P`,
`Ψ (g • z, c) = g • Ψ (z, c)`, with `f (Ψ (z, c)) = c` and `Ψ (z, c₀) = i z`. -/
theorem Manifold.IsSubmersion.exists_equivariant_diffeomorph_prod_of_contractibleSpace
    {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [T2Space P] [SigmaCompactSpace P]
    [IsManifold I ∞ P] [BoundarylessManifold I P] [MulAction G P] [ContMDiffSMul J I ∞ G P]
    {U : Opens F} [ContractibleSpace U] {f : P → U} (hf : IsSubmersion I 𝓘(ℝ, F) ∞ f)
    (hfp : IsProperMap f) (hfG : ∀ (g : G) x, f (g • x) = f x) (c₀ : U) {i : L → P}
    (hi : IsSmoothEmbedding IL I ∞ i) (hrange : range i = f ⁻¹' {c₀})
    (hiG : ∀ (g : G) z, i (g • z) = g • i z) :
    ∃ Ψ : (L × U) ≃ₘ⟮IL.prod 𝓘(ℝ, F), I⟯ P, (∀ z c, f (Ψ (z, c)) = c) ∧
      (∀ z, Ψ (z, c₀) = i z) ∧ ∀ (g : G) z c, Ψ (g • z, c) = g • Ψ (z, c) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have (g : G) : ContMDiff I I ∞ (fun x : P ↦ g • x) :=
    ContMDiffSMul.contMDiff_const_smul (I := J) (I' := I) (M := P) (n := ∞) g
  have : ContMDiffConstSMul I ∞ G P := ⟨this⟩
  have : IsManifold I (∞ + 1) P := .of_le (n := ∞) (by simp)
  -- Choose a smooth metric for which `G` acts by isometries, and lift orthogonally to the fibres.
  refine TauCeti.of_forall_riemannianBundle_inner_mfderiv (I := I) (M := P) J G fun hinner ↦ ?_
  have hD := hf.isEhresmannConnection_orthogonal_ker_mfderiv (m := ∞) (by simp)
  obtain ⟨Ψ, hΨf, hΨ₀, hΨ⟩ :=
    hD.exists_diffeomorph_prod_of_contractibleSpace hf.contMDiff hfp c₀ hi hrange
  refine ⟨Ψ, hΨf, hΨ₀, fun g z c ↦ (hΨ (g • ·) ((contMDiff_const_smul g).mdifferentiable
    (n := ∞) (by simp)) (funext (hfG g)) (fun x v hv ↦ mfderiv_smul_mem_orthogonal_ker hinner
      (hf.contMDiff.mdifferentiable (by simp)) hfG g x hv) z (g • z) c (hiG g z).symm).symm⟩

namespace TauCeti.Manifold

/-- **Equivariant identification of all levels over a contractible open set of regular values.**
Let a compact group `G` act smoothly on a σ-compact manifold `M`, and let `μ : M → F` be a smooth
`G`-invariant map. Let `U ⊆ F` be a contractible open set over which `μ` is proper and every point
is a regular point of `μ`, and let `i : L → M` be a `G`-equivariant smooth embedding with image the
level `μ⁻¹(c₀)`, `c₀ ∈ U`. Then there is a `G`-equivariant diffeomorphism `Ψ : L × U ≃ μ⁻¹(U)` with
`μ (Ψ (z, c)) = c` and `Ψ (z, c₀) = i z`.

The open submanifold `μ⁻¹(U)` is written as its invariant core, which is all of it since `μ` is
invariant, so that it carries the action of `G`. -/
theorem exists_equivariant_diffeomorph_prod_of_contractibleSpace
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M]
    [IsManifold I ∞ M] [I.Boundaryless] [MulAction G M] [ContinuousSMul G M]
    [ContMDiffSMul J I ∞ G M] {μ : M → F} (hμ : ContMDiff I 𝓘(ℝ, F) ∞ μ)
    (hμG : ∀ (g : G) x, μ (g • x) = μ x) (U : Opens F) [ContractibleSpace U]
    (hμp : IsProperMap ((U : Set F).restrictPreimage μ))
    (hreg : ∀ x, μ x ∈ U → IsRegularPoint I 𝓘(ℝ, F) μ x) (c₀ : U) {i : L → M}
    (hi : IsSmoothEmbedding IL I ∞ i) (hrange : range i = μ ⁻¹' {(c₀ : F)})
    (hiG : ∀ (g : G) z, i (g • z) = g • i z) :
    ∃ Ψ : (L × U) ≃ₘ⟮IL.prod 𝓘(ℝ, F), I⟯
        ((Opens.comap ⟨μ, hμ.continuous⟩ U).invariantCore G),
      (∀ z c, μ (Ψ (z, c)) = c) ∧ (∀ z, (Ψ (z, c₀) : M) = i z) ∧
      ∀ (g : G) z c, Ψ (g • z, c) = g • Ψ (z, c) := by
  -- As `μ` is invariant, the invariant core of `μ⁻¹(U)` is `μ⁻¹(U)`.
  have hcore : (Opens.comap ⟨μ, hμ.continuous⟩ U).invariantCore G =
      Opens.comap ⟨μ, hμ.continuous⟩ U :=
    Opens.invariantCore_eq_self_iff.2 fun g x hx ↦ by
      simpa only [Opens.mem_comap, ContinuousMap.coe_mk, hμG] using hx
  set W := (Opens.comap ⟨μ, hμ.continuous⟩ U).invariantCore G
  have hW (x : M) : x ∈ W ↔ μ x ∈ U := by rw [hcore]; exact Iff.rfl
  let f : W → U := fun x ↦ ⟨μ x, (hW x).1 x.property⟩
  have hf : ContMDiff I 𝓘(ℝ, F) ∞ f :=
    hμ.restrict_of_val_eq fun _ ↦ rfl
  have hfp : IsProperMap f :=
    hμp.comp (Homeomorph.setCongr (congrArg SetLike.coe hcore)).isProperMap
  have hfs (x : W) : Surjective (mfderiv I 𝓘(ℝ, F) f x) := fun v ↦ by
    obtain ⟨w, hw⟩ := isRegularPoint_iff.1 (hreg x ((hW x).1 x.property)) v
    exact ⟨w, (mfderiv_apply_of_subtype_val_comp_eq (A := μ) (f := f) rfl w).trans hw⟩
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have : LocallyCompactSpace W := W.isOpen.locallyCompactSpace
  have hiW (z : L) : i z ∈ W := by
    have hz : i z ∈ μ ⁻¹' {(c₀ : F)} := hrange ▸ mem_range_self z
    exact (hW _).2 (by rw [show μ (i z) = c₀ from hz]; exact c₀.property)
  obtain ⟨Ψ, hΨf, hΨ₀, hΨ⟩ :=
    (hf.isSubmersionOfComplement_of_surjective_mfderiv (by simp) hfs).isSubmersion
      |>.exists_equivariant_diffeomorph_prod_of_contractibleSpace J G hfp
        (fun g x ↦ Subtype.ext (hμG g x)) c₀ (hi.codRestrict W hiW)
        (by
          ext x
          have hx := Set.ext_iff.1 hrange x
          simp only [mem_range, mem_preimage, mem_singleton_iff, Subtype.ext_iff] at hx ⊢
          exact hx)
        (fun g z ↦ Subtype.ext (hiG g z))
  exact ⟨Ψ, fun z c ↦ congrArg Subtype.val (hΨf z c), fun z ↦ congrArg Subtype.val (hΨ₀ z), hΨ⟩

end TauCeti.Manifold
