/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import TauCeti.Geometry.Manifold.GroupAction.FixedTangentSubspace
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Invariants.OrbitType

import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.GroupAction.EquivariantSlice
import TauCeti.Geometry.Manifold.ConstantRank.Level
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.RegularLevel
import TauCeti.Geometry.Symplectic.Lagrangian.Presymplectic
import TauCeti.RepresentationTheory.Invariants.Semisimple

/-!
# Orbit-type pieces of a moment level

Let a Lie group `G` act smoothly on a manifold `M` with a nondegenerate two-form `σ` and a
coadjoint-equivariant moment map `μ : M → 𝔤*`, and let `K` be a compact subgroup of `G`. For a
proper action, the points of `M` with stabilizer exactly `K` and `K`-fixed tangent spaces
`(T_x M)^K` of a given dimension form an embedded submanifold `M_K` whose tangent spaces are those
fixed spaces, when `K` acts by isometries and preserves `σ`
(`exists_isSymplecticSubmanifoldEmbedding_setOf_stabilizer_eq`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`). A level `μ⁻¹(c)`, singular or not, meets `M_K` in a
smooth piece: this file shows that `μ⁻¹(c) ∩ M_K` is an embedded submanifold of `M_K`, with tangent
spaces `ker dμ_x ∩ (T_x M)^K`, on which `σ` restricts to a form whose null directions are the
orbit directions `𝔤_c · x ∩ (T_x M)^K` of the coadjoint stabilizer `𝔤_c`. In the theory of
singular reduction of Lerman and Sjamaar, for the level `c = 0`, which `G` preserves, the strata of
the reduced space `μ⁻¹(0) / G` are the quotients of such pieces by the free action of `N(K) / K`.

**The image of the fixed vectors.** At a point `x` with compact stabilizer, the differential `dμ_x`
intertwines the tangent representation of `G_x` with the coadjoint representation
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.differential_tangentRepresentation_apply`). The
tangent representation of a compact group is semisimple, so `dμ_x` maps the fixed vectors onto the
fixed vectors of its image
(`Representation.IntertwiningMap.map_invariants_eq_range_inf_invariants`),
and that image is the annihilator `𝔤_x⁰` of the isotropy algebra
(`TauCeti.SmoothTwoForm.IsMomentMap.range_differential`). Hence

`dμ_x ((T_x M)^{G_x}) = 𝔤_x⁰ ∩ (𝔤*)^{G_x}`

(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.map_differential_invariants_tangentRepresentation`).

**Constant range.** Along `M_K` the stabilizer is `K` at every point, and the isotropy algebra is
determined by the stabilizer (`TauCeti.Lie.isotropy_fundamental_eq_of_stabilizer_eq`), so the
right-hand side does not depend on the point. The restriction of `μ` to `M_K` therefore has a
differential whose image is one fixed subspace of `𝔤*`, so it has constant rank. It is in general
not a submersion, but by the constant-rank level theorem
(`TauCeti.exists_constantRankFiber_smoothEmbedding`) its levels are still embedded submanifolds,
with tangent spaces the kernels of its differential. This holds for any smooth map `ι : N → M` whose
values have stabilizer `K` and whose tangent images are the fixed tangent spaces, such as the
inclusion of a piece of `M_K`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_isSmoothEmbedding_coe_setOf_apply_eq`), and
for the pieces of `M_K` themselves
(`exists_isSmoothEmbedding_setOf_stabilizer_eq_apply_eq`, in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`).

**The null directions.** A map whose tangent images are `S_K = ker dμ_x ∩ (T_x M)^K` pulls `σ`
back to a form whose kernel consists of the vectors sent to `S_K ∩ S_K^σ = 𝔤_c · x ∩ (T_x M)^K`
(`ker_bilinFormAt_mpullback_of_range_eq_inf_fixedTangentSubspace`, in the namespace
`TauCeti.SmoothTwoForm.IsMomentMap`),
by the pointwise computation
`TauCeti.SmoothTwoForm.IsMomentMap.ker_differential_inf_invariants_inf_orthogonal`.

## References

* E. Lerman and R. Sjamaar, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422, Section 2 (the pieces `μ⁻¹(0) ∩ M_K` and their reduction by `N(K) / K`).
* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, Proposition 11 and Corollary 12.
-/

public section

noncomputable section

open Bundle MulAction Module
open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M} {μ : M → Dual ℝ (GroupLieAlgebra I G)}

/-! ### The differential on fixed tangent vectors -/

namespace SmoothTwoForm.IsEquivariantMomentMap

variable (h : σ.IsEquivariantMomentMap μ) {x : M}
  (hd : ∀ g ∈ stabilizer G x, MDifferentiableAt I' I' (fun y : M ↦ g • y) x)

include h in
/-- **The differential of an equivariant moment map is equivariant for the stabilizer.** At `x`,
`dμ_x` intertwines the tangent representation of the stabilizer `G_x` with the coadjoint
representation: `dμ_x (dg_x v) = Ad*_g (dμ_x v)` for `g ∈ G_x`. -/
theorem differential_tangentRepresentation_apply (g : stabilizer G x) (v : TangentSpace I' x) :
    h.toIsMomentMap.differential x (tangentRepresentation hd g v) =
      Lie.coadjointRepresentation ℝ I G g (h.toIsMomentMap.differential x v) := by
  -- `dμ_{g • x}` and `dμ_x` agree, both being maps out of the model space `E'`.
  have key : ∀ y (_ : y = x) (w : E'),
      h.toIsMomentMap.differential y w = h.toIsMomentMap.differential x w := by
    rintro _ rfl w
    rfl
  rw [tangentRepresentation_apply]
  exact (key _ (mem_stabilizer_iff.1 g.property) _).symm.trans
    (h.differential_smul_mfderiv (g : G) x v)

include h in
/-- **The image of the fixed tangent vectors under the differential of a moment map.** At a point
`x` with compact stabilizer where `σ` is nondegenerate, the differential of an equivariant moment
map maps the tangent vectors fixed by `G_x` onto the covectors fixed by `G_x` that annihilate the
isotropy algebra: `dμ_x ((T_x M)^{G_x}) = 𝔤_x⁰ ∩ (𝔤*)^{G_x}`. -/
theorem map_differential_invariants_tangentRepresentation
    (hσx : (σ.bilinFormAt x).Nondegenerate) (hx : IsCompact (stabilizer G x : Set G)) :
    (tangentRepresentation hd).toRepresentation.invariants.map
        (h.toIsMomentMap.differential x) =
      ((InfinitesimalAction.fundamental I G I' M).isotropy x).toSubmodule.dualAnnihilator ⊓
        Representation.invariants
          ((Lie.coadjointRepresentation ℝ I G).comp (stabilizer G x).subtype) := by
  have := isSemisimpleRepresentation_tangentRepresentation_of_isCompact_stabilizer I hx hd
  rw [← h.toIsMomentMap.range_differential hσx]
  -- `dμ_x` is an intertwining map out of the semisimple tangent representation.
  let f : Representation.IntertwiningMap (tangentRepresentation hd).toRepresentation
      ((Lie.coadjointRepresentation ℝ I G).comp (stabilizer G x).subtype :
        Representation ℝ (stabilizer G x) _) :=
    { toLinearMap := h.toIsMomentMap.differential x
      isIntertwining' := fun g ↦ LinearMap.ext fun v ↦
        h.differential_tangentRepresentation_apply hd g v }
  exact f.map_invariants_eq_range_inf_invariants

/-! ### Levels along orbit-type pieces -/

section Level

variable [T2Space M] [BoundarylessManifold I' M]
  {F H'' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H''] {J : ModelWithCorners ℝ F H''} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H'' N] [IsManifold J ∞ N] {ι : N → M}

omit [FiniteDimensional ℝ F] [J.Boundaryless] [T2Space M] [IsManifold J ∞ N]
  [BoundarylessManifold I' M] in
include h in
/-- The chain rule for the components `y ↦ (μ (ι y) (b i))ᵢ` of `μ ∘ ι` in a basis `b`: their
differential is the differential of the components of `μ` composed with `dι`. -/
private theorem mfderiv_components_comp (hι : ContMDiff J I' ∞ ι) (y : N) :
    mfderiv J 𝓘(ℝ, Fin (finrank ℝ (GroupLieAlgebra I G)) → ℝ)
        (fun y i ↦ μ (ι y) (Module.finBasis ℝ (GroupLieAlgebra I G) i)) y =
      (mfderiv I' 𝓘(ℝ, Fin (finrank ℝ (GroupLieAlgebra I G)) → ℝ)
        (fun x i ↦ μ x (Module.finBasis ℝ (GroupLieAlgebra I G) i)) (ι y)).comp
          (mfderiv J I' ι y) := by
  have hc := (h.toIsMomentMap.contMDiff_components (Module.finBasis ℝ (GroupLieAlgebra I G))
    (ι y)).mdifferentiableAt (by simp)
  rw [← mfderiv_comp y hc ((hι y).mdifferentiableAt (by simp)), Function.comp_def]

omit [FiniteDimensional ℝ F] [J.Boundaryless] [T2Space M] [IsManifold J ∞ N]
  [BoundarylessManifold I' M] in
/-- The differential of the components `y ↦ (μ (ι y) (b i))ᵢ` of `μ ∘ ι` in a basis `b` is
`dμ ∘ dι` read in that basis. -/
private theorem mfderiv_components_comp_apply (hι : ContMDiff J I' ∞ ι) (y : N)
    (w : TangentSpace J y) :
    mfderiv J 𝓘(ℝ, Fin (finrank ℝ (GroupLieAlgebra I G)) → ℝ)
        (fun y i ↦ μ (ι y) (Module.finBasis ℝ (GroupLieAlgebra I G) i)) y w =
      fun i ↦ h.toIsMomentMap.differential (ι y) (mfderiv J I' ι y w)
        (Module.finBasis ℝ (GroupLieAlgebra I G) i) := by
  rw [h.mfderiv_components_comp hι y, ContinuousLinearMap.comp_apply]
  funext i
  exact h.toIsMomentMap.mfderiv_components_apply _ (ι y) _ i

omit [FiniteDimensional ℝ F] [J.Boundaryless] [T2Space M] [IsManifold J ∞ N]
  [BoundarylessManifold I' M] in
/-- The image of the differential of the components of `μ ∘ ι` is the image under the
coordinates of `𝔤*` of `dμ (im dι)`. -/
private theorem range_mfderiv_components_comp (hι : ContMDiff J I' ∞ ι) (y : N) :
    LinearMap.range (mfderiv J 𝓘(ℝ, Fin (finrank ℝ (GroupLieAlgebra I G)) → ℝ)
        (fun y i ↦ μ (ι y) (Module.finBasis ℝ (GroupLieAlgebra I G) i)) y :
          F →L[ℝ] Fin (finrank ℝ (GroupLieAlgebra I G)) → ℝ).toLinearMap =
      ((LinearMap.range (mfderiv J I' ι y).toLinearMap).map
        (h.toIsMomentMap.differential (ι y))).map
          (LinearMap.pi fun i ↦
            Module.Dual.eval ℝ _ (Module.finBasis ℝ (GroupLieAlgebra I G) i)) := by
  rw [← LinearMap.range_comp, ← LinearMap.range_comp]
  congr 1
  exact LinearMap.ext fun w ↦ h.mfderiv_components_comp_apply hι y w

omit [FiniteDimensional ℝ F] [J.Boundaryless] [T2Space M] [BoundarylessManifold I' M]
  [IsManifold J ∞ N] in
include h in
/-- At a point `y` with `G_{ι y} = K` and `im dι_y = (T M)^K`, the image of the differential of
the components of `μ ∘ ι` is the image under the coordinates of `𝔤*` of `𝔤_x⁰ ∩ (𝔤*)^K`,
`x = ι y`. -/
private theorem range_mfderiv_components_comp_eq (hσ : σ.IsNondegenerate)
    (hι : ContMDiff J I' ∞ ι) {K : Subgroup G} (hKc : IsCompact (K : Set G)) {y : N}
    (hK : stabilizer G (ι y) = K)
    (hrange : LinearMap.range (mfderiv J I' ι y).toLinearMap = fixedTangentSubspace I' K (ι y)) :
    LinearMap.range (mfderiv J 𝓘(ℝ, Fin (finrank ℝ (GroupLieAlgebra I G)) → ℝ)
        (fun y i ↦ μ (ι y) (Module.finBasis ℝ (GroupLieAlgebra I G) i)) y :
          F →L[ℝ] Fin (finrank ℝ (GroupLieAlgebra I G)) → ℝ).toLinearMap =
      (((InfinitesimalAction.fundamental I G I' M).isotropy (ι y)).toSubmodule.dualAnnihilator ⊓
        Representation.invariants ((Lie.coadjointRepresentation ℝ I G).comp K.subtype)).map
          (LinearMap.pi fun i ↦
            Module.Dual.eval ℝ _ (Module.finBasis ℝ (GroupLieAlgebra I G) i)) := by
  have hd : ∀ g ∈ stabilizer G (ι y), MDifferentiableAt I' I' (fun x : M ↦ g • x) (ι y) :=
    fun g _ ↦ (ContMDiffSMul.contMDiff_const_smul (I := I) (n := ∞) g).mdifferentiableAt (by simp)
  rw [h.range_mfderiv_components_comp hι y, hrange,
    ← invariants_tangentRepresentation_eq_fixedTangentSubspace_of_stabilizer_eq hK hd,
    h.map_differential_invariants_tangentRepresentation hd (hσ.nondegenerate_bilinFormAt (ι y))
      (hK ▸ hKc), hK]

omit [FiniteDimensional ℝ F] [J.Boundaryless] [T2Space M] [BoundarylessManifold I' M]
  [IsManifold J ∞ N] in
/-- The kernel of the differential of the components of `μ ∘ ι` is the kernel of `dμ ∘ dι`. -/
private theorem ker_mfderiv_components_comp (hι : ContMDiff J I' ∞ ι) (z : N) :
    LinearMap.ker (mfderiv J 𝓘(ℝ, Fin (finrank ℝ (GroupLieAlgebra I G)) → ℝ)
        (fun y i ↦ μ (ι y) (Module.finBasis ℝ (GroupLieAlgebra I G) i)) z :
          F →L[ℝ] Fin (finrank ℝ (GroupLieAlgebra I G)) → ℝ).toLinearMap =
      (LinearMap.ker (h.toIsMomentMap.differential (ι z))).comap
        (mfderiv J I' ι z).toLinearMap := by
  rw [h.mfderiv_components_comp hι z, ContinuousLinearMap.toLinearMap_comp, LinearMap.ker_comp,
    h.toIsMomentMap.ker_mfderiv_components_eq_ker_differential]

omit [FiniteDimensional ℝ F] [J.Boundaryless] [IsManifold J ∞ N] in
include h in
/-- Along a map whose values all have stabilizer `K` and whose tangent images are the `K`-fixed
tangent vectors, the image of the differential of the components of `μ ∘ ι` is one and the same
subspace at every point: the isotropy algebra at `ι y` only depends on the stabilizer `K`. -/
private theorem exists_forall_range_mfderiv_components_comp_eq (hσ : σ.IsNondegenerate)
    (hι : ContMDiff J I' ∞ ι) {K : Subgroup G} (hKc : N → IsCompact (K : Set G))
    (hK : ∀ y, stabilizer G (ι y) = K)
    (hrange : ∀ y,
      LinearMap.range (mfderiv J I' ι y).toLinearMap = fixedTangentSubspace I' K (ι y)) :
    ∃ V : Submodule ℝ (Fin (finrank ℝ (GroupLieAlgebra I G)) → ℝ), ∀ y,
      LinearMap.range (mfderiv J 𝓘(ℝ, Fin (finrank ℝ (GroupLieAlgebra I G)) → ℝ)
        (fun y i ↦ μ (ι y) (Module.finBasis ℝ (GroupLieAlgebra I G) i)) y :
          F →L[ℝ] Fin (finrank ℝ (GroupLieAlgebra I G)) → ℝ).toLinearMap = V := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  rcases isEmpty_or_nonempty N with hN | ⟨⟨y₀⟩⟩
  · exact ⟨⊥, isEmptyElim⟩
  refine ⟨_, fun y ↦ (h.range_mfderiv_components_comp_eq hσ hι (hKc y) (hK y) (hrange y)).trans
    (Eq.trans ?_ (h.range_mfderiv_components_comp_eq hσ hι (hKc y₀) (hK y₀) (hrange y₀)).symm)⟩
  rw [Lie.isotropy_fundamental_eq_of_stabilizer_eq ((hK y).trans (hK y₀).symm)]

/-- **Levels of a moment map along an orbit-type piece are embedded submanifolds.** Let `σ` be
nondegenerate, let `K` be a subgroup of `G`, compact unless `N` is empty, and let `ι : N → M` be a
smooth map whose values all have stabilizer `K` and whose tangent images are the tangent vectors
fixed by `K`, such as the inclusion of a piece of the orbit-type set `M_K`. Then the level
`{y | μ (ι y) = c}` is an embedded submanifold of `N`, and `ι` maps its tangent space at `z` onto
`ker dμ ∩ (T M)^K` at `ι z`. No regularity of the value `c` is assumed. -/
theorem exists_isSmoothEmbedding_coe_setOf_apply_eq (hσ : σ.IsNondegenerate)
    (hι : ContMDiff J I' ∞ ι) {K : Subgroup G} (hKc : N → IsCompact (K : Set G))
    (hK : ∀ y, stabilizer G (ι y) = K)
    (hrange : ∀ y, LinearMap.range (mfderiv J I' ι y).toLinearMap = fixedTangentSubspace I' K (ι y))
    (c : Dual ℝ (GroupLieAlgebra I G)) :
    ∃ (n : ℕ) (C : ChartedSpace (Fin n → ℝ) {y : N // μ (ι y) = c}),
      letI := C
      IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ {y : N // μ (ι y) = c} ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin n → ℝ) J ∞ (Subtype.val : {y : N // μ (ι y) = c} → N) ∧
      ∀ z : {y : N // μ (ι y) = c},
        LinearMap.range (mfderiv 𝓘(ℝ, Fin n → ℝ) I' (ι ∘ Subtype.val) z).toLinearMap =
          LinearMap.ker (h.toIsMomentMap.differential (ι z)) ⊓ fixedTangentSubspace I' K (ι z) := by
  set b := Module.finBasis ℝ (GroupLieAlgebra I G)
  set f : N → Fin (finrank ℝ (GroupLieAlgebra I G)) → ℝ := fun y i ↦ μ (ι y) (b i)
  have hf : ContMDiff J 𝓘(ℝ, Fin (finrank ℝ (GroupLieAlgebra I G)) → ℝ) ∞ f :=
    (h.toIsMomentMap.contMDiff_components b).comp hι
  obtain ⟨V, hV⟩ := h.exists_forall_range_mfderiv_components_comp_eq hσ hι hKc hK hrange
  have hp (y : N) : μ (ι y) = c ↔ f y = fun i ↦ c (b i) :=
    ⟨fun hy ↦ by simp [f, hy], fun hy ↦ b.ext fun i ↦ congrFun hy i⟩
  -- The level of `f` is an embedded submanifold by the constant-rank level theorem, and its atlas
  -- is carried to `{y | μ (ι y) = c}` along the identity of points.
  obtain ⟨a, hman, hemb, htan⟩ := exists_constantRankFiber_smoothEmbedding (c := fun i ↦ c (b i))
    (r := finrank ℝ V)
    hf.contMDiffOn isOpen_univ (by simp) (fun _ _ ↦ Set.mem_univ _)
    (fun y _ ↦ by
      rw [mfderivRank_def]
      exact congrArg (fun W : Submodule ℝ (Fin (finrank ℝ (GroupLieAlgebra I G)) → ℝ) ↦
        finrank ℝ W) (hV y))
  let e : {y : N // μ (ι y) = c} ≃ₜ {y : N // f y = fun i ↦ c (b i)} :=
    (Homeomorph.refl N).subtype hp
  let := a
  let := e.pullbackChartedSpace (H := Fin (finrank ℝ F - finrank ℝ V) → ℝ)
  let D := e.pullbackDiffeomorph 𝓘(ℝ, Fin (finrank ℝ F - finrank ℝ V) → ℝ) ∞
  -- `D` does not move points.
  have hD : (Subtype.val : {y : N // μ (ι y) = c} → N) = Subtype.val ∘ D := by
    funext z
    rw [Function.comp_apply, Homeomorph.coe_pullbackDiffeomorph,
      Homeomorph.subtype_apply_coe (Homeomorph.refl N) hp z, Homeomorph.refl_apply, id_eq]
  have := e.pullback_isManifold 𝓘(ℝ, Fin (finrank ℝ F - finrank ℝ V) → ℝ) ∞
  refine ⟨finrank ℝ F - finrank ℝ V, inferInstance, inferInstance, ?_, fun z ↦ ?_⟩
  · rw [hD]
    exact isSmoothEmbedding_comp_diffeomorph D hemb
  -- On the level of `f`, `dι` maps `T (level) = ker df = dι⁻¹ (ker dμ)` onto `im dι ∩ ker dμ`.
  have hlevel (w : {y : N // f y = fun i ↦ c (b i)}) (x : N) (hx : w.val = x) :
      LinearMap.range (mfderiv 𝓘(ℝ, Fin (finrank ℝ F - finrank ℝ V) → ℝ) I' (ι ∘ Subtype.val)
          w).toLinearMap =
        LinearMap.ker (h.toIsMomentMap.differential (ι x)) ⊓ fixedTangentSubspace I' K (ι x) := by
    subst hx
    rw [mfderiv_comp w ((hι w.val).mdifferentiableAt (by simp))
        (hemb.contMDiff.mdifferentiableAt (by simp)), ContinuousLinearMap.toLinearMap_comp,
      LinearMap.range_comp, htan, h.ker_mfderiv_components_comp hι, Submodule.map_comap_eq,
      hrange, inf_comm]
  -- Precomposing with the diffeomorphism `D` does not change the tangent image.
  conv_lhs => rw [hD, ← Function.comp_assoc]
  rw [(D.isLocalDiffeomorph z).range_mfderiv_comp (by simp)]
  exact hlevel (D z) z (congrFun hD z).symm

end Level

section OrbitTypePiece

variable [I.Boundaryless] [I'.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I' x)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun x : M ↦ TangentSpace I' x)] [ProperSMul G M]

/-- **Orbit-type pieces of a moment level.** Let a Lie group act properly on `M`, with a
nondegenerate two-form `σ` and an equivariant moment map `μ`, and let `K` be a subgroup acting by
isometries and preserving `σ` (it is compact as soon as some point has stabilizer `K`, the action
being proper). The points with stabilizer exactly `K` and fixed tangent space of dimension `d`
form a symplectic submanifold `P` of `M`
(`exists_isSymplecticSubmanifoldEmbedding_setOf_stabilizer_eq`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`),
and for every value `c`, regular or not, its points with `μ = c` form an embedded submanifold of
`P` whose tangent space at `z` is `ker dμ_z ∩ (T_z M)^K`. -/
theorem exists_isSmoothEmbedding_setOf_stabilizer_eq_apply_eq (hσ : σ.IsNondegenerate)
    {K : Subgroup G}
    (hK : ∀ k ∈ K, ∀ (x : M) (u w : TangentSpace I' x),
      inner ℝ (mfderiv I' I' (k • ·) x u) (mfderiv I' I' (k • ·) x w) = inner ℝ u w)
    (hσK : ∀ k ∈ K, SmoothForm.mpullback (fun y : M ↦ k • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) k) σ = σ)
    {d : ℕ} {L : Submodule ℝ E'} (hL : finrank ℝ L = d) (c : Dual ℝ (GroupLieAlgebra I G)) :
    ∃ C : ChartedSpace L ↥({y : M | stabilizer G y = K} ∩ fixedPointsOfFinrank I' K M d),
      letI := C
      IsManifold 𝓘(ℝ, L) ∞ ↥({y : M | stabilizer G y = K} ∩ fixedPointsOfFinrank I' K M d) ∧
      hσ.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, L)
        (Subtype.val : ↥({y : M | stabilizer G y = K} ∩ fixedPointsOfFinrank I' K M d) → M) ∧
      ∃ (n : ℕ) (C' : ChartedSpace (Fin n → ℝ)
          {y : ↥({y : M | stabilizer G y = K} ∩ fixedPointsOfFinrank I' K M d) // μ y = c}),
        letI := C'
        IsManifold 𝓘(ℝ, Fin n → ℝ) ∞
          {y : ↥({y : M | stabilizer G y = K} ∩ fixedPointsOfFinrank I' K M d) // μ y = c} ∧
        Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, L) ∞
          (Subtype.val : {y : ↥({y : M | stabilizer G y = K} ∩
            fixedPointsOfFinrank I' K M d) // μ y = c} → _) ∧
        ∀ z : {y : ↥({y : M | stabilizer G y = K} ∩ fixedPointsOfFinrank I' K M d) // μ y = c},
          LinearMap.range
              (mfderiv 𝓘(ℝ, Fin n → ℝ) I'
                ((Subtype.val : ↥({y : M | stabilizer G y = K} ∩
                  fixedPointsOfFinrank I' K M d) → M) ∘ Subtype.val) z).toLinearMap =
            LinearMap.ker (h.toIsMomentMap.differential z.val.val) ⊓
              fixedTangentSubspace I' K z.val.val := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  obtain ⟨C, hCM, hemb, hrange⟩ :=
    hσ.exists_isSymplecticSubmanifoldEmbedding_setOf_stabilizer_eq I K hK hσK hL
  let := C
  refine ⟨C, hCM, hemb, h.exists_isSmoothEmbedding_coe_setOf_apply_eq hσ
    hemb.isSmoothEmbedding.contMDiff
    (fun y ↦ y.property.1 ▸ ProperSMul.isCompact_stabilizer (G := G) (y : M))
    (fun y ↦ y.property.1) hrange c⟩

end OrbitTypePiece

end SmoothTwoForm.IsEquivariantMomentMap

/-! ### The null directions on an orbit-type piece of a level -/

namespace SmoothTwoForm.IsMomentMap

variable {F H'' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H''] {J : ModelWithCorners ℝ F H''}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H'' N] [IsManifold J ∞ N]

/-- **The null directions of the form on an orbit-type piece of a level.** Let `K` be a compact
subgroup of `G` preserving a nondegenerate `σ`, and let `j : N → M` be a smooth map whose tangent
image at `z` is `ker dμ ∩ (T M)^K` at a point `j z` with stabilizer `K` where the cocycle of `μ`
vanishes, such as the inclusion of a level of `μ` along an orbit-type piece. Then the kernel of the
pulled-back form `j^* σ` at `z` consists of the tangent vectors that `dj_z` sends into
`𝔤_c · x ∩ (T_x M)^K`, `x = j z`, the orbit directions of the stabilizer `𝔤_c` of `c = μ(x)` fixed
by `K`. -/
theorem ker_bilinFormAt_mpullback_of_range_eq_inf_fixedTangentSubspace
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    {K : Subgroup G} (hKc : IsCompact (K : Set G))
    (hσK : ∀ k ∈ K, SmoothForm.mpullback (fun y : M ↦ k • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) k) σ = σ)
    {j : N → M} (hj : ContMDiff J I' ∞ j) {z : N} (hK : stabilizer G (j z) = K)
    (hc : σ.momentCocycle (InfinitesimalAction.fundamental I G I' M) μ (j z) = 0)
    (hrange : LinearMap.range (mfderiv J I' j z).toLinearMap =
      LinearMap.ker (h.differential (j z)) ⊓ fixedTangentSubspace I' K (j z)) :
    LinearMap.ker ((SmoothForm.mpullback j hj σ).bilinFormAt z) =
      ((lieAnnihilator ℝ (GroupLieAlgebra I G) (μ (j z))).toSubmodule.map
          ((InfinitesimalAction.fundamental I G I' M).eval (j z)) ⊓
        fixedTangentSubspace I' K (j z)).comap (mfderiv J I' j z).toLinearMap := by
  have hd : ∀ k ∈ stabilizer G (j z), MDifferentiableAt I' I' (fun y : M ↦ k • y) (j z) :=
    fun k _ ↦ (ContMDiffSMul.contMDiff_const_smul (I := I) (n := ∞) k).mdifferentiableAt (by simp)
  have key := h.ker_differential_inf_invariants_inf_orthogonal (hσ := hσ)
    (hσG := fun k hk ↦ hσK k (hK ▸ hk)) (hx := hK ▸ hKc) (hd := hd) (hc := hc)
  rw [invariants_tangentRepresentation_eq_fixedTangentSubspace_of_stabilizer_eq hK hd,
    ← hrange] at key
  -- `dj_z v` always lies in the tangent image `S`, so lying in `S^σ` is lying in `S ∩ S^σ`.
  rw [hσ.ker_bilinFormAt_mpullback_eq_comap_orthogonal hj z, ← key]
  ext v
  simp only [Submodule.mem_comap, Submodule.mem_inf, LinearMap.mem_range_self, true_and]

end SmoothTwoForm.IsMomentMap

end TauCeti
